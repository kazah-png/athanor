#!/usr/bin/env python3
"""Render the README figures from a real ATHANOR knowledge graph.

Every number and label drawn here is read from the persisted graph written by
`athanor demo` (default: artifacts/knowledge/graph.json). Nothing is typed in
by hand, so the figures can be regenerated after any run:

    python scripts/render_figures.py --graph artifacts/knowledge/graph.json \
        --out assets/figures

Standard library only. Output: four self-contained SVG files.
"""

from __future__ import annotations

import argparse
import collections
import json
import math
import os
import pathlib
import stat
import tempfile
import unicodedata
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape, quoteattr

# Palette shared with assets/social-preview.svg.
BG = "#0E1116"
PANEL = "#151B23"
LINE = "#2A3441"
TEXT = "#F2F5F8"
MUTED = "#93A1B0"
AMBER = "#E8A33D"      # hand-written / trusted library
TEAL = "#4CC9C0"       # kernel-verified
CORAL = "#F0605A"      # refuted
VIOLET = "#9D8CF0"     # inconclusive
FONT = "Arial, Helvetica, sans-serif"
MONO = "Consolas, 'DejaVu Sans Mono', monospace"

STATUS_STYLE = [
    ("formally_verified", "kernel-verified", TEAL),
    ("refuted", "refuted (kernel certificate)", CORAL),
    ("inconclusive", "inconclusive", VIOLET),
]


# Include every other recorded status when rendering a partial run.
# These counts describe the persisted data, not status transitions.
OTHER_STATUS_STYLE = [
    ("proposed", "proposed", "#B1BAC4"),
    ("formalized", "formalized", "#6BB5E8"),
    ("under_investigation", "under investigation", "#F5C941"),
    ("experimentally_supported", "experimentally supported", "#86C46C"),
    ("proof_attempted", "proof attempted", "#DF95CF"),
    ("open", "open", "#B4A17B"),
    ("axiom_dependent", "axiom dependent", "#F38B45"),
]


def status_styles(counts):
    seen = {tag for tag, _, _ in STATUS_STYLE + OTHER_STATUS_STYLE}
    return (STATUS_STYLE
            + [style for style in OTHER_STATUS_STYLE if counts.get(style[0], 0)]
            + [(tag, f"unrecognized: {tag}", MUTED)
               for tag in sorted(set(counts) - seen)])


def domain(node):
    return node.get("domain") or "unknown"


def empty_figure(title, heading, detail):
    return svg_doc(1200, 240, title, [
        t(40, 52, heading, 26, TEXT, 700),
        t(40, 112, detail, 17, MUTED),
    ])


def text_width(s: str, size: float) -> float:
    """Conservative approximate advances for the compact SVG layouts."""
    width = 0.0
    for char in s:
        if unicodedata.combining(char):
            continue
        if unicodedata.east_asian_width(char) in ("W", "F"):
            width += 1.0
        elif char in "MWmw@%&":
            width += 1.0
        elif not char.isascii():
            width += 0.9
        elif char.isupper():
            width += 0.75
        elif char.isdigit():
            width += 0.62
        else:
            width += 0.58
    return width * size


def svg_doc(w: int, h: int, title: str, body: list[str]) -> str:
    return "\n".join(
        [
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" '
            f'width="{w}" height="{h}" role="img" aria-label={quoteattr(title)}>',
            f"<title>{escape(title)}</title>",
            "<defs>",
            f'<marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" '
            f'markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
            f'<path d="M0,0 L10,5 L0,10 z" fill="{MUTED}"/></marker>',
            "</defs>",
            f'<rect width="{w}" height="{h}" fill="{BG}" rx="14"/>',
            *body,
            "</svg>",
            "",
        ]
    )


def compact_text(s: str, size: float, width: float) -> str:
    """Fit a compact label using the renderer's approximate font metrics.

    Preserve both ends (often a count or differentiating ID suffix) rather
    than dropping the whole tail. The caller retains the full text in the
    SVG accessible label and tooltip.
    """
    if text_width(s, size) <= width:
        return s

    def candidate(n):
        prefix, suffix = (n + 1) // 2, n // 2
        return s[:prefix] + "…" + (s[-suffix:] if suffix else "")

    left, right = 0, len(s) - 1
    while left < right:
        middle = (left + right + 1) // 2
        if text_width(candidate(middle), size) <= width:
            left = middle
        else:
            right = middle - 1
    return candidate(left)


def wrap_text(s: str, size: float, width: float) -> list[str]:
    """Wrap at word boundaries, or within a token wider than the panel.

    Widths use the same approximate advances as compact labels. Scan
    long tokens once; no character is discarded except layout whitespace.
    The caller retains the original full label for accessibility.
    """
    lines = []
    line = []
    occupied = 0.0
    space = text_width(" ", size)
    for word in s.split():
        length = text_width(word, size)
        if line and occupied + space + length > width:
            lines.append("".join(line))
            line, occupied = [], 0.0
        if line:
            line.append(" ")
            occupied += space
        if length <= width:
            line.append(word)
            occupied += length
        else:
            for char in word:
                advance = text_width(char, size)
                if line and occupied + advance > width:
                    lines.append("".join(line))
                    line, occupied = [], 0.0
                line.append(char)
                occupied += advance
    if line:
        lines.append("".join(line))
    return lines


def t(x, y, s, size=16, fill=TEXT, weight=400, anchor="start", family=FONT,
      *, full_text=None):
    value = str(s)
    full = full_text is not None and full_text != value
    accessible = f" aria-label={quoteattr(full_text)}" if full else ""
    tooltip = f"<title>{escape(full_text)}</title>" if full else ""
    return (
        f'<text x="{x:.1f}" y="{y:.1f}" fill="{fill}" font-family="{family}" '
        f'font-size="{size}" font-weight="{weight}" text-anchor="{anchor}"{accessible}>'
        f"{escape(value)}{tooltip}</text>"
    )


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON object key")
        result[key] = value
    return result


def _nonfinite(_value):
    raise ValueError("nonfinite JSON number")


def _finite_float(value):
    result = float(value)
    if not math.isfinite(result):
        _nonfinite(value)
    return result


def _nonempty_string(value):
    return isinstance(value, str) and bool(value.strip())


def validate_snapshot(graph):
    """Check the inventory used for counts, not its proofs or provenance."""
    if (not isinstance(graph, dict)
            or not isinstance(graph.get("nodes"), list)
            or not isinstance(graph.get("edges"), list)):
        raise ValueError("expected an object with node and edge arrays")
    ids = set()
    for i, node in enumerate(graph["nodes"]):
        if (not isinstance(node, dict)
                or not _nonempty_string(node.get("id"))
                or not _nonempty_string(node.get("kind"))):
            raise ValueError(f"node {i}: expected a nonempty string ID and kind")
        if node["id"] in ids:
            raise ValueError("duplicate recorded node ID")
        ids.add(node["id"])
        status = node.get("status")
        if ((node["kind"] == "conjecture" or status is not None)
                and not _nonempty_string(status)):
            raise ValueError(f"node {i}: invalid recorded status")
        if node.get("domain") is not None and not isinstance(node["domain"], str):
            raise ValueError(f"node {i}: invalid domain")
        metadata = node.get("metadata", {})
        if not isinstance(metadata, dict):
            raise ValueError(f"node {i}: metadata must be an object")
        if node["kind"] != "conjecture":
            continue
        for key in ("formalization", "refutation_certificate"):
            if key in metadata and not isinstance(metadata[key], dict):
                raise ValueError(f"node {i}: invalid recorded check")
        for key, value in metadata.items():
            if not key.startswith("proof_search"):
                continue
            # Preserve the historical list and object forms, but a string
            # or dictionary masquerading as an attempt list is not a count.
            attempts = value.get("attempts", []) if isinstance(value, dict) else value
            if (not isinstance(attempts, list)
                    or any(not isinstance(attempt, dict) for attempt in attempts)):
                raise ValueError(f"node {i}: invalid recorded attempt list")
    for i, edge in enumerate(graph["edges"]):
        if (not isinstance(edge, dict)
                or not all(_nonempty_string(edge.get(key))
                           for key in ("from", "to", "relation"))):
            raise ValueError(f"edge {i}: expected string endpoints and relation")
    # Reachability, cycles and witness geometry remain panel diagnostics.


def source_signature(info: os.stat_result) -> tuple:
    """Compare observations without treating them as a filesystem lease."""
    return (info.st_dev, info.st_ino, info.st_mode, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns)


def source_metadata(path: pathlib.Path) -> os.stat_result:
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise OSError(f"not a regular input snapshot: {path}")
    return info


def check_source(path: pathlib.Path, original: os.stat_result) -> None:
    try:
        current = source_metadata(path)
    except OSError as exc:
        raise OSError(f"input snapshot changed: {path}") from exc
    if source_signature(current) != source_signature(original):
        raise OSError(f"input snapshot changed: {path}")


def read_snapshot(path: pathlib.Path, *, expected_size: int | None = None) -> tuple[bytes, os.stat_result]:
    """Read exactly one observed regular file, without following a final symlink."""
    original = source_metadata(path)
    if expected_size is not None and original.st_size != expected_size:
        raise OSError(f"unexpected file size: {path}")
    flags = (os.O_RDONLY | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_NOFOLLOW", 0)
             | getattr(os, "O_BINARY", 0) | getattr(os, "O_CLOEXEC", 0))
    fd = os.open(path, flags)
    try:
        if source_signature(os.fstat(fd)) != source_signature(original):
            raise OSError(f"input snapshot changed before read: {path}")
        data = bytearray()
        # A growing input cannot keep this read running past its observed
        # extent. The extra byte distinguishes a clean EOF from growth.
        while len(data) <= original.st_size:
            chunk = os.read(fd, min(65536, original.st_size + 1 - len(data)))
            if not chunk:
                break
            data.extend(chunk)
        if (len(data) != original.st_size
                or source_signature(os.fstat(fd)) != source_signature(original)):
            raise OSError(f"input snapshot changed during read: {path}")
        check_source(path, original)
        return bytes(data), original
    finally:
        os.close(fd)


def load_snapshot(path: pathlib.Path) -> tuple[dict, os.stat_result]:
    data, original = read_snapshot(path)
    graph = json.loads(data.decode("utf-8"), object_pairs_hook=_unique_object,
                       parse_constant=_nonfinite, parse_float=_finite_float)
    validate_snapshot(graph)
    return graph, original


def load(path: pathlib.Path) -> dict:
    return load_snapshot(path)[0]


def conjectures(graph: dict) -> list[dict]:
    return [n for n in graph["nodes"] if n["kind"] == "conjecture"]


def kernel_checks(node: dict) -> int:
    """Number of Lean invocations recorded on a conjecture node."""
    m = node.get("metadata", {})
    count = 1 if "formalization" in m else 0
    count += 1 if "refutation_certificate" in m else 0
    for key, value in m.items():
        if not key.startswith("proof_search"):
            continue
        if isinstance(value, dict):
            count += len(value.get("attempts", []))
        elif isinstance(value, list):
            count += len(value)
    return count


# --------------------------------------------------------------------------
# 1. Pipeline with real counts
# --------------------------------------------------------------------------
def figure_pipeline(graph: dict) -> str:
    conj = conjectures(graph)
    by_status = collections.Counter(n["status"] for n in conj)
    checks = sum(kernel_checks(n) for n in conj)
    trusted = sum(
        1 for n in graph["nodes"] if n.get("metadata", {}).get("trusted_file") is True
    )
    w = 1200
    body = [
        t(40, 52, "One research run, end to end", 26, TEXT, 700),
        t(40, 80, "Counts read from the supplied knowledge graph snapshot.", 15, MUTED),
    ]
    stages = [
        ("PROMETHEUS", "propose", [f"{len(conj)} conjectures", "from data + patterns"], AMBER),
        ("COMPILER", "formalise", ["Lean elaborates", "each statement"], MUTED),
        ("ERIS", "falsify", ["exhaustive + seeded", f"random search"], CORAL),
        ("ARCHIMEDES", "prove", ["generic strategies,", "lemma reuse"], TEAL),
        ("LEAN KERNEL", "decide", [f"{checks} kernel checks", f"trusted nodes: {trusted}"], TEXT),
    ]
    bw, bh, gap, top = 196, 150, 34, 120
    for i, (name, verb, lines, color) in enumerate(stages):
        x = 40 + i * (bw + gap)
        body.append(
            f'<rect x="{x}" y="{top}" width="{bw}" height="{bh}" rx="12" '
            f'fill="{PANEL}" stroke="{color}" stroke-width="2"/>'
        )
        body.append(t(x + 18, top + 36, name, 18, color, 700))
        body.append(t(x + 18, top + 60, verb, 14, MUTED))
        for j, line in enumerate(lines):
            body.append(t(x + 18, top + 96 + j * 22, line, 15, TEXT))
        if i < len(stages) - 1:
            ax = x + bw + 4
            body.append(
                f'<line x1="{ax}" y1="{top + bh / 2}" x2="{ax + gap - 8}" y2="{top + bh / 2}" '
                f'stroke="{MUTED}" stroke-width="2" marker-end="url(#arrow)"/>'
            )
    # Verdict strip.
    y = 318
    x = 40
    body.append(t(x, y, "Statuses", 15, MUTED, 700))
    x += 90
    for status, label, color in status_styles(by_status):
        n = by_status.get(status, 0)
        full = f"{n} {label}"
        chip = compact_text(full, 15, w - 40 - 130 - 34)
        cw = text_width(chip, 15) + 34
        if x + cw > w - 40:
            x, y = 130, y + 40
        body.append(
            f'<rect x="{x}" y="{y - 20}" width="{cw:.0f}" height="30" rx="15" '
            f'fill="{PANEL}" stroke="{color}" stroke-width="1.5"/>'
        )
        body.append(f'<circle cx="{x + 15}" cy="{y - 5}" r="5" fill="{color}"/>')
        body.append(t(x + 27, y, chip, 15, TEXT, full_text=full))
        x += cw + 14
    body.append(
        t(40, y + 48, "Only the Lean kernel can mark a claim verified or refuted; "
              "a bounded search without a proof stays inconclusive.", 14, MUTED)
    )
    return svg_doc(w, y + 82, "ATHANOR research pipeline with real counts", body)


# --------------------------------------------------------------------------
# 2. Outcomes by domain
# --------------------------------------------------------------------------
def figure_outcomes(graph: dict) -> str:
    conj = conjectures(graph)
    if not conj:
        return empty_figure("Conjecture outcomes by domain", "No recorded conjectures",
                            "The graph contains no conjecture nodes to count.")
    # Accumulate the sparse domain/status inventory in one pass. Sort
    # only the observed domain labels and each row's observed statuses;
    # empty status/domain pairs are never materialized or scanned.
    counts = collections.defaultdict(collections.Counter)
    totals = collections.Counter()
    by_status = collections.Counter()
    for node in conj:
        d, status = domain(node), node["status"]
        counts[d][status] += 1
        totals[d] += 1
        by_status[status] += 1
    domains = sorted(counts, key=lambda d: (-totals[d], d))
    styles = status_styles(by_status)
    style_index = {status: i for i, (status, _, _) in enumerate(styles)}
    maxn = max(totals.values())
    w = 1200
    left, right, top, row = 230, 120, 120, 54
    unit = (w - left - right) / maxn
    body = [
        t(40, 52, "Epistemic status of every generated conjecture, by domain", 26, TEXT, 700),
        t(40, 80, "Statuses are never merged into a confidence score; each bar counts nodes in the graph.", 15, MUTED),
    ]
    for i, d in enumerate(domains):
        y = top + i * row
        full = d.replace("_", " ")
        shown = compact_text(full, 17, left - 16 - 40)
        body.append(t(left - 16, y + 25, shown, 17, TEXT, 400, "end", full_text=full))
        x = left
        for status in sorted(counts[d], key=style_index.__getitem__):
            _, label, color = styles[style_index[status]]
            n = counts[d][status]
            bw = n * unit
            visible_width = bw - min(2, bw / 4)
            segment = f"{d} · {label}: {n}"
            body.append(f'<rect x="{x:.6f}" y="{y + 4}" width="{visible_width:.6f}" '
                        f'height="30" rx="5" fill="{color}" aria-label={quoteattr(segment)}>'
                        f"<title>{escape(segment)}</title></rect>")
            # Narrow segments would overlap their neighbours. Retain the
            # exact count in the segment title even when it cannot fit.
            if text_width(str(n), 15) + 8 <= visible_width:
                body.append(t(x + visible_width / 2, y + 25, n, 15, BG, 700, "middle"))
            x += bw
        total = totals[d]
        body.append(t(x + 10, y + 25, f"{total}", 15, MUTED))
    # Gridline for scale.
    base = top + row * len(domains)
    body.append(f'<line x1="{left}" y1="{base}" x2="{w - right}" y2="{base}" stroke="{LINE}" stroke-width="1"/>')
    lx = left
    ly = base + 46
    for status, label, color in styles:
        n = by_status.get(status, 0)
        full = f"{label}: {n}"
        item = compact_text(full, 15, w - 40 - left - 64)
        item_width = text_width(item, 15) + 64
        if lx + item_width > w - 40:
            lx, ly = left, ly + 30
        body.append(f'<rect x="{lx}" y="{ly - 14}" width="16" height="16" rx="3" fill="{color}"/>')
        body.append(t(lx + 24, ly, item, 15, TEXT, full_text=full))
        lx += item_width
    return svg_doc(w, ly + 44, "Conjecture outcomes by domain", body)


# --------------------------------------------------------------------------
# 3. Graph-theory dependency DAG
# --------------------------------------------------------------------------
def figure_dag(graph: dict) -> str:
    title = "Graph-theory dependency DAG"
    nodes = {}
    for node in graph["nodes"]:
        if node["id"] in nodes:
            return empty_figure(title, "Duplicate recorded node IDs",
                                "Cannot identify dependency endpoints unambiguously.")
        nodes[node["id"]] = node
    deps = collections.defaultdict(set)
    for e in graph["edges"]:
        if e["relation"] == "depends_on":
            deps[e["from"]].add(e["to"])
    roots = [n["id"] for n in conjectures(graph)
             if n.get("domain") == "graph_theory" and n["status"] == "formally_verified"]
    if not roots:
        return empty_figure(title, "No verified graph-theory results",
                            "The graph contains no formally_verified graph-theory conjectures.")
    keep: set[str] = set()
    stack = list(roots)
    while stack:
        x = stack.pop()
        if x in keep:
            continue
        if x not in nodes:
            return empty_figure(title, "Missing recorded dependency endpoint",
                                "A displayed result refers to a node absent from this snapshot.")
        keep.add(x)
        stack.extend(deps.get(x, ()))
    # Iterative longest-path layering from nodes with no incoming edge.
    # An incomplete topological traversal means the reachable graph is
    # cyclic; report that fact instead of silently dropping edges or
    # recursing until Python's stack limit. This is a layout check only.
    parents = collections.defaultdict(set)
    for x in sorted(keep):
        for y in sorted(deps.get(x, ())):
            parents[y].add(x)
    pending = {x: len(parents[x]) for x in keep}
    ready = collections.deque(sorted(x for x in keep if not pending[x]))
    depth = {x: 0 for x in keep}
    visited = 0
    while ready:
        x = ready.popleft()
        visited += 1
        for y in sorted(deps.get(x, ())):
            depth[y] = max(depth[y], depth[x] + 1)
            pending[y] -= 1
            if not pending[y]:
                ready.append(y)
    if visited != len(keep):
        return empty_figure(title, "Recorded dependencies contain a cycle",
                            "The reachable dependency graph cannot be layered as a DAG.")
    nlayers = max(depth.values()) + 1
    layers = collections.defaultdict(list)
    for x in sorted(keep):
        layers[depth[x]].append(x)

    def label(x: str) -> str:
        n = nodes[x]
        if x.startswith("conj:graph-"):
            s = x[len("conj:graph-"):]
            for a, b in [("degree-sum", "deg-sum"), ("odd-count", "odd"), ("-eq-2x-", " = 2·"),
                         ("-le-2x-", " ≤ 2·"), ("-le-", " ≤ "), ("-even", " even")]:
                s = s.replace(a, b)
            return s
        if x.startswith("ax:"):
            return x[len("ax:"):]
        return n.get("metadata", {}).get("proof_name", x).replace("Athanor.Graph.", "")

    def kind_color(n: dict) -> str:
        if n["kind"] == "axiom":
            return MUTED
        if n.get("metadata", {}).get("trusted_file") is True:
            return AMBER
        if n.get("status") == "formally_verified":
            return TEAL
        if n.get("status") == "refuted":
            return CORAL
        return MUTED

    def how(x: str) -> str:
        n = nodes[x]
        if n["kind"] == "axiom":
            return "Lean axiom (recorded)"
        if n.get("metadata", {}).get("trusted_file") is True:
            return "library, hand-written"
        status = n.get("status")
        if status != "formally_verified":
            return "recorded: " + status.replace("_", " ") if status else "status not recorded"
        proof = nodes.get(f"proof:{x}", {}).get("metadata", {})
        strat = proof.get("strategy", "")
        rnd = proof.get("round")
        if "induction" in strat:
            kind = "induction"
        elif "fact" in strat:
            kind = "from facts"
        else:
            kind = strat
        detail = f" · {kind}" if kind else ""
        if rnd == 2:
            detail += " · round 2"
        return "recorded verified" + detail

    # Barycentre sweeps (down, then up) to reduce crossings.
    order = {x: float(i) for lvl in layers for i, x in enumerate(layers[lvl])}

    def sweep(lvls, neighbours):
        for lvl in lvls:
            def key(x):
                nb = [order[y] for y in sorted(neighbours(x)) if y in order]
                return (sum(nb) / len(nb) if nb else order[x], x)
            layers[lvl].sort(key=key)
            for i, x in enumerate(layers[lvl]):
                order[x] = float(i)

    for _ in range(6):
        sweep(range(1, nlayers), lambda x: parents[x])
        sweep(range(nlayers - 2, -1, -1), lambda x: [y for y in deps.get(x, ()) if y in keep])

    bw, bh = 214, 58
    hgap, vgap = 22, 70
    widest = max(len(v) for v in layers.values())
    w = max(1200, int(widest * (bw + hgap) + 80))
    top = 120
    h = top + nlayers * (bh + vgap) + 40
    pos = {}
    for lvl in range(nlayers):
        y = top + lvl * (bh + vgap)
        items = layers[lvl]
        span = len(items) * bw + (len(items) - 1) * hgap
        x0 = (w - span) / 2
        for i, x in enumerate(items):
            pos[x] = (x0 + i * (bw + hgap), y)

    body = [
        t(40, 52, "Graph theory: recorded dependencies of verified results", 26, TEXT, 700),
        t(40, 80, "Teal: recorded verified. Amber: trusted-file library. Coral: refuted. "
                  "Gray: other or unknown. Arrows point to recorded dependencies.", 15, MUTED),
    ]
    for x in sorted(keep):
        for y in sorted(deps.get(x, ())):
            if y not in keep:
                continue
            (x1, y1), (x2, y2) = pos[x], pos[y]
            body.append(
                f'<line x1="{x1 + bw / 2:.1f}" y1="{y1 + bh:.1f}" x2="{x2 + bw / 2:.1f}" '
                f'y2="{y2 - 3:.1f}" stroke="{MUTED}" stroke-width="1.4" opacity="0.8" '
                f'marker-end="url(#arrow)"/>'
            )
    for x in sorted(keep):
        px, py = pos[x]
        n = nodes[x]
        color = kind_color(n)
        body.append(
            f'<rect x="{px:.1f}" y="{py:.1f}" width="{bw}" height="{bh}" rx="10" '
            f'fill="{PANEL}" stroke="{color}" stroke-width="2"/>'
        )
        full_name, full_status = label(x), how(x)
        body.append(t(px + bw / 2, py + 25, compact_text(full_name, 15, bw - 24),
                      15, TEXT, 700, "middle", full_text=full_name))
        body.append(t(px + bw / 2, py + 45, compact_text(full_status, 12.5, bw - 24),
                      12.5, color, 400, "middle", full_text=full_status))
    return svg_doc(w, h, "Graph-theory dependency DAG", body)


# --------------------------------------------------------------------------
# 4. A refuting witness, drawn
# --------------------------------------------------------------------------
def _witness_geometry(record: dict) -> tuple[int, list[tuple[int, int]]]:
    """Parse recorded display geometry, not a certificate or proof check."""
    value = record["vertices"]
    if isinstance(value, str) and value.isascii() and value.isdecimal():
        nverts = int(value)
    elif type(value) is int and value >= 0:
        nverts = value
    else:
        raise ValueError("invalid recorded vertex count")
    edges = json.loads(record["edges"].replace("(", "[").replace(")", "]"))
    if not isinstance(edges, list):
        raise ValueError("recorded edges are not a list")
    result = []
    for pair in edges:
        if (not isinstance(pair, list) or len(pair) != 2 or
                any(type(v) is not int or not 0 <= v < nverts for v in pair)):
            raise ValueError("invalid recorded edge endpoint")
        result.append(tuple(pair))
    return nverts, result


def figure_counterexample(graph: dict) -> str:
    title = "Refuting counterexample"
    nodes = {}
    for node in graph["nodes"]:
        if node["id"] in nodes:
            return empty_figure(title, "Duplicate recorded node IDs",
                                "Cannot identify a unique witness, target and certificate.")
        nodes[node["id"]] = node
    ces = {}
    malformed = False
    for node in graph["nodes"]:
        if node["kind"] != "counterexample" or domain(node) != "graph_theory":
            continue
        if not node["id"].startswith("ce:"):
            continue
        target_id = node["id"][len("ce:"):]
        target_node = nodes.get(target_id, {})
        cert = nodes.get(f"thm:{target_id}-refutation", {})
        meta = node.get("metadata", {})
        witness = meta.get("witness")
        record = witness.get("witness", witness) if isinstance(witness, dict) else None
        if (target_node.get("kind") == "conjecture"
                and domain(target_node) == "graph_theory"
                and target_node.get("status") == "refuted"
                and cert.get("kind") == "theorem"
                and cert.get("status") == "formally_verified"
                and meta.get("lean_verified") is True
                and isinstance(record, dict)
                and isinstance(record.get("edges"), str)
                and "vertices" in record):
            try:
                nverts, edges = _witness_geometry(record)
            except (ValueError, RecursionError):
                malformed = True
                continue
            ces[node["id"]] = (record, nverts, edges)
    if not ces:
        if malformed:
            return empty_figure(title, "Invalid recorded graph witness",
                                "The snapshot contains malformed vertex or edge display data.")
        return empty_figure(title, "No recorded certified graph counterexample",
                            "No refuted graph conjecture with a recorded witness and certificate was found.")
    witness_id = min(ces)
    target = witness_id[len("ce:"):]
    conj = nodes[target]
    w_meta, nverts, edges = ces[witness_id]
    cert = nodes.get(f"thm:{target}-refutation", {})
    axioms = cert.get("metadata", {}).get("axioms", [])
    search = conj.get("metadata", {}).get("search", {})
    examined = search.get("examined")
    training = conj.get("metadata", {}).get("conjecture", {}).get("training_instances")
    lean = conj.get("lean_statement", "")
    lean = lean.replace("∀ (g : Athanor.Graph.EdgeList) (n : Nat),", "∀ g n,")
    lean = lean.replace("Athanor.Graph.", "")

    w, h = 1200, 540
    body = [
        t(40, 52, "Recorded graph counterexample and certificate", 26, TEXT, 700),
        t(40, 80, "Witness and certificate as stored in the knowledge graph.", 15, MUTED),
    ]
    # Drawing panel.
    body.append(f'<rect x="40" y="110" width="430" height="390" rx="12" fill="{PANEL}" stroke="{LINE}"/>')
    loops = sum(1 for a, b in edges if a == b)
    # This fixed-size drawing panel is only for small witnesses. Keep the
    # recorded counts for larger ones rather than clipping nodes/loops or
    # allocating vertex positions proportional to an arbitrary input count.
    nonloop_counts = collections.Counter(tuple(sorted((a, b))) for a, b in edges if a != b)
    draw_geometry = (nverts <= 3 and len(edges) <= 12 and
                     max(collections.Counter(a for a, b in edges if a == b).values(), default=0) <= 3
                     and all(count == 1 and b-a == 1 for (a, b), count in nonloop_counts.items()))
    if not draw_geometry:
        body.append(t(255, 280, "Witness drawing omitted", 22, TEXT, 700, "middle"))
        body.append(t(255, 315, "Geometry exceeds the simple panel layout.", 15, MUTED, 400, "middle"))
    else:
        cx0 = 255
        cy = 340
        spacing = 160
        xs = [cx0 + (i - (nverts - 1) / 2) * spacing for i in range(nverts)]
        loop_count = collections.Counter()
        for a, b in edges:
            if a == b:
                k = loop_count[a]
                loop_count[a] += 1
                r = 34 + 22 * k
                x = xs[a]
                body.append(
                    f'<path d="M {x - 10:.1f} {cy - 12} C {x - r - 30:.1f} {cy - 2 * r - 40:.1f}, '
                    f'{x + r + 30:.1f} {cy - 2 * r - 40:.1f}, {x + 10:.1f} {cy - 12}" '
                    f'fill="none" stroke="{CORAL}" stroke-width="3"/>'
                )
            else:
                body.append(
                    f'<line x1="{xs[a]:.1f}" y1="{cy}" x2="{xs[b]:.1f}" y2="{cy}" '
                    f'stroke="{CORAL}" stroke-width="3"/>'
                )
        for i, x in enumerate(xs):
            body.append(f'<circle cx="{x:.1f}" cy="{cy}" r="16" fill="{TEXT}"/>')
            body.append(t(x, cy + 6, i, 15, BG, 700, "middle"))
    caption = f"{nverts} " + ("vertex" if nverts == 1 else "vertices")
    caption += f" · {len(edges)} " + ("edge" if len(edges) == 1 else "edges")
    caption += " (all loops)" if loops == len(edges) and edges else f" ({loops} loops)"
    body.append(t(255, 470, compact_text(caption, 15, 390), 15,
                  MUTED, 400, "middle", full_text=caption))

    # Facts panel.
    x = 510
    head = f"Conjecture ({training} training graphs recorded)" if training else "Conjecture"
    lines = [(head, MUTED, 14, FONT, 400)]
    lines.append((conj["statement"], TEXT, 17, FONT, 700))
    lines += [
        ("", TEXT, 8, FONT, 400),
        ("Lean statement (namespace and binder types elided)", MUTED, 14, FONT, 400),
        (lean, TEXT, 15, MONO, 400),
        ("", TEXT, 8, FONT, 400),
        ("Recorded witness", MUTED, 14, FONT, 400),
    ]
    description = (f"g = {edges},  n = {nverts}" if draw_geometry
                   else f"n = {nverts}, edge records = {len(edges)}")
    lines.append((description, TEXT, 15, MONO, 400))
    condition = search.get("failing_condition")
    if condition:
        lines.append((f"violates  {condition.replace('Athanor.Graph.', '')}",
                      CORAL, 15, MONO, 700))
    lines += [
        (" · ".join(f"{k} = {v}" for k, v in search.get("invariants", {}).items()), MUTED, 14, MONO, 400),
        ("", TEXT, 8, FONT, 400),
        ("Verdict", MUTED, 14, FONT, 400),
        (f"recorded refutation · axioms {', '.join(axioms)}", TEAL, 15, FONT, 700),
        (f"found after {examined} edge lists in the {w_meta.get('phase', '')} phase" if examined else "", MUTED, 14, FONT, 400),
    ]
    y = 140
    for s, color, size, fam, weight in lines:
        if not s:
            y += size + 12
            continue
        wrapped = wrap_text(s, size, w - x - 50)
        # One accessible name for the entire field, not a series of
        # duplicated names for its visually wrapped lines.
        grouped = wrapped != [s]
        if grouped:
            body.append(f'<g role="group" aria-label={quoteattr(s)}><title>{escape(s)}</title>')
        for line in wrapped:
            body.append(t(x, y, line, size, color, weight, family=fam))
            y += size + 12
        if grouped:
            body.append("</g>")
        if not wrapped:
            y += size + 12
    return svg_doc(w, max(h, y + 20), title, body)


def destination_metadata(path: pathlib.Path, source_stat: os.stat_result):
    """Report a replaceable regular target without following a final symlink."""
    try:
        info = path.lstat()
    except FileNotFoundError:
        return None
    if not stat.S_ISREG(info.st_mode) or not (info.st_mode & 0o222):
        raise OSError(f"not a writable regular figure destination: {path}")
    if os.path.samestat(info, source_stat):
        raise OSError(f"figure destination aliases the input snapshot: {path}")
    return info


def unchanged_destination(before, after):
    """Best-effort identity/content/mode observation, not a path lease."""
    if before is None or after is None:
        return before is after
    return (os.path.samestat(before, after)
            and before.st_size == after.st_size
            and before.st_mtime_ns == after.st_mtime_ns
            and before.st_mode == after.st_mode)


def directory_identity(path: pathlib.Path) -> tuple:
    info = path.lstat()
    if not stat.S_ISDIR(info.st_mode):
        raise OSError(f"not a regular figure directory: {path}")
    return info.st_dev, info.st_ino, info.st_mode


def _write_stage_data(path, stream, data):
    """Write the bytes to the already-open, exclusive staging file."""
    return stream.write(data)


class FigureStage:
    """Own only the staging entries actually created by this publication."""

    def __init__(self, directory: pathlib.Path):
        self.path = pathlib.Path(tempfile.mkdtemp(prefix=".figures-", dir=directory))
        self.identity = directory_identity(self.path)
        self.entries = {}

    def check_directory(self):
        try:
            current = directory_identity(self.path)
        except OSError as exc:
            raise OSError(f"figure stage directory changed: {self.path}") from exc
        if current != self.identity:
            raise OSError(f"figure stage directory changed: {self.path}")

    def check_entry(self, name):
        self.check_directory()
        path = self.path / name
        try:
            info = path.lstat()
        except OSError as exc:
            raise OSError(f"staged figure changed: {path}") from exc
        if (not stat.S_ISREG(info.st_mode)
                or source_signature(info) != source_signature(self.entries[name])):
            raise OSError(f"staged figure changed: {path}")

    def write(self, name, data, previous):
        self.check_directory()
        path = self.path / name
        # The exclusive open records ownership before any encoder WRITE
        # or flush can fail. The final path is not a trusted file identity.
        with path.open("xb") as stream:
            self.entries[name] = os.fstat(stream.fileno())
            if _write_stage_data(path, stream, data) != len(data):
                raise OSError(f"short write while staging {name}")
            stream.flush()
            if previous is not None:
                mode = stat.S_IMODE(previous.st_mode) & 0o777
                if hasattr(os, "fchmod"):
                    os.fchmod(stream.fileno(), mode)
                else:
                    # On platforms without fchmod, check the still-open
                    # file's named entry before the mode update.
                    self.entries[name] = os.fstat(stream.fileno())
                    self.check_entry(name)
                    path.chmod(mode)
            self.entries[name] = os.fstat(stream.fileno())
            if self.entries[name].st_size != len(data):
                raise OSError(f"staged figure size changed: {path}")
        self.check_entry(name)

    def cleanup(self):
        # Do not recursively remove a substituted directory, or unlink
        # foreign entries merely because their names match an output.
        for name, created in self.entries.items():
            try:
                self.check_directory()
                path = self.path / name
                observed = path.lstat()
                if stat.S_ISREG(observed.st_mode) and os.path.samestat(created, observed):
                    path.unlink()
            except OSError:
                pass
        try:
            self.check_directory()
            self.path.rmdir()
        except OSError:
            pass


def publish_figures(out: pathlib.Path, encoded: dict[str, bytes],
                    source: pathlib.Path, *, source_stat: os.stat_result | None = None) -> None:
    """Stage a complete set, then replace each fixed destination separately."""
    if source_stat is None:
        source_stat = source_metadata(source)
    check_source(source, source_stat)
    if any(not isinstance(name, str) or name in ("", ".", "..")
           or "/" in name or "\\" in name or pathlib.Path(name).name != name
           for name in encoded):
        raise OSError("figure destinations must be ordinary leaf names")
    out.mkdir(parents=True, exist_ok=True)
    try:
        resolved = out.resolve(strict=True)
    except (OSError, RuntimeError) as exc:
        raise OSError(f"cannot resolve figure output directory: {out}") from exc
    output_identity = directory_identity(resolved)

    def check_output_directory():
        try:
            unchanged = (out.resolve(strict=True) == resolved
                         and directory_identity(resolved) == output_identity)
        except (OSError, RuntimeError) as exc:
            raise OSError(f"figure output directory changed: {out}") from exc
        if not unchanged:
            raise OSError(f"figure output directory changed: {out}")

    targets = {name: out / name for name in encoded}
    before = {name: destination_metadata(path, source_stat)
              for name, path in targets.items()}
    check_output_directory()
    # Resolve the original directory for temporary creation and cleanup
    # rather than follow a caller's alias again after rendering.
    stage = FigureStage(resolved)
    try:
        for name, data in encoded.items():
            stage.write(name, data, before[name])
        # Recheck the whole inventory before replacing any target.
        check_output_directory()
        for name, path in targets.items():
            stage.check_entry(name)
            if not unchanged_destination(before[name], destination_metadata(path, source_stat)):
                raise OSError(f"figure destination changed while staging: {path}")
        check_source(source, source_stat)
        published = []
        for name, path in targets.items():
            try:
                # A later target can change after the initial inventory
                # check. Each rename remains independent, not a transaction.
                check_output_directory()
                stage.check_entry(name)
                check_source(source, source_stat)
                if not unchanged_destination(before[name], destination_metadata(path, source_stat)):
                    raise OSError(f"figure destination changed before replacement: {path}")
                os.replace(stage.path / name, path)
            except OSError as exc:
                completed = ", ".join(published) or "none"
                raise OSError(f"cannot replace {path} (already published: {completed}): {exc}") from exc
            published.append(name)
    finally:
        stage.cleanup()


def check_figures(out: pathlib.Path, encoded: dict[str, bytes],
                  source: pathlib.Path, *, source_stat: os.stat_result) -> None:
    """Compare four rendered byte streams with observed files, without writes."""
    check_source(source, source_stat)
    try:
        resolved = out.resolve(strict=True)
        identity = directory_identity(resolved)
    except (OSError, RuntimeError) as exc:
        raise OSError(f"cannot resolve figure output directory: {out}") from exc
    observed = {}
    for name, expected in encoded.items():
        path = resolved / name
        actual, info = read_snapshot(path, expected_size=len(expected))
        if actual != expected:
            raise OSError(f"figure bytes differ: {name}")
        observed[path] = info
    # Report success only after every file and the captured input have
    # survived a final metadata check. This is not a filesystem lease.
    for path, info in observed.items():
        check_source(path, info)
    check_source(source, source_stat)
    try:
        unchanged = (out.resolve(strict=True) == resolved
                     and directory_identity(resolved) == identity)
    except (OSError, RuntimeError) as exc:
        raise OSError(f"figure output directory changed: {out}") from exc
    if not unchanged:
        raise OSError(f"figure output directory changed: {out}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--graph", default="artifacts/knowledge/graph.json")
    ap.add_argument("--out", default="assets/figures")
    ap.add_argument("--check", action="store_true",
                    help="compare rendered SVG bytes with existing files without writing")
    args = ap.parse_args()
    try:
        source = pathlib.Path(args.graph)
        graph, source_stat = load_snapshot(source)
        figures = {
            "pipeline.svg": figure_pipeline(graph),
            "outcomes.svg": figure_outcomes(graph),
            "graph-theory-dag.svg": figure_dag(graph),
            "counterexample.svg": figure_counterexample(graph),
        }
        # Encode and check every panel before touching existing output.
        # XML escaping alone does not reject illegal XML characters.
        encoded = {name: svg.encode("utf-8") for name, svg in figures.items()}
        for svg in encoded.values():
            ET.fromstring(svg)
    except (OSError, ValueError, TypeError, KeyError, AttributeError,
            RecursionError, ET.ParseError) as exc:
        ap.error(f"invalid snapshot: {exc}")
    out = pathlib.Path(args.out)
    if args.check:
        try:
            check_figures(out, encoded, source, source_stat=source_stat)
        except OSError as exc:
            ap.error(f"cannot check figures: {exc}")
        print(f"checked {len(encoded)} figures (exact bytes)")
        return
    try:
        publish_figures(out, encoded, source, source_stat=source_stat)
    except OSError as exc:
        ap.error(f"cannot publish figures: {exc}")
    for name in encoded:
        print(f"wrote {out / name}")


if __name__ == "__main__":
    main()
