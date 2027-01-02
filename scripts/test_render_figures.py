"""Reporting regressions; synthetic snapshots, no research run required."""
from __future__ import annotations

import json
import os
import pathlib
import random
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import xml.etree.ElementTree as ET

from render_figures import (
    domain, figure_counterexample, figure_dag, figure_outcomes, figure_pipeline,
    check_figures, load_snapshot, publish_figures, read_snapshot, svg_doc, text_width,
)

HERE = pathlib.Path(__file__).resolve().parent
NS = "{http://www.w3.org/2000/svg}"


def labels(svg):
    return [node.text for node in ET.fromstring(svg).iter(NS + "text")]


def conjecture(name, status, domain=None):
    node = {"id": name, "kind": "conjecture", "status": status,
            "statement": "A < B & C"}
    if domain is not None:
        node["domain"] = domain
    return node


class FigureTests(unittest.TestCase):
    def test_partial_run_counts_all_ten_wire_statuses_separately(self):
        tags = [
            "formally_verified", "refuted", "inconclusive", "proposed",
            "formalized", "under_investigation", "experimentally_supported",
            "proof_attempted", "open", "axiom_dependent",
        ]
        nodes = [conjecture(str(i), tag, "arithmetic") for i, tag in enumerate(tags)]
        nodes.extend([
            conjecture("missing-domain", "proposed"),
            conjecture("empty-domain", "proposed", ""),
            conjecture("future", "future<&", "arithmetic"),
            {"id": "library", "kind": "theorem", "status": "formally_verified",
             "metadata": {"trusted_file": True}},
        ])
        graph = {"nodes": nodes, "edges": []}
        pipeline = figure_pipeline(graph)
        outcomes = figure_outcomes(graph)
        p, o = labels(pipeline), labels(outcomes)
        for label in ("kernel-verified", "refuted (kernel certificate)", "inconclusive",
                      "formalized", "under investigation", "experimentally supported",
                      "proof attempted", "open", "axiom dependent", "unrecognized: future<&"):
            self.assertIn(f"1 {label}", p)
            self.assertIn(f"{label}: 1", o)
        self.assertIn("3 proposed", p)
        self.assertIn("proposed: 3", o)
        self.assertIn("13 conjectures", p)
        self.assertIn("trusted nodes: 1", p)
        self.assertFalse(any("audit " in label for label in p if label))
        self.assertIn("unknown", o)
        self.assertIn("11", o)  # arithmetic total
        self.assertIn("2", o)   # absent/empty domain total
        # The extra statuses require more than the original legend height.
        self.assertGreater(int(ET.fromstring(pipeline).attrib["height"]), 400)
        self.assertGreater(int(ET.fromstring(outcomes).attrib["height"]), 318)

    def test_long_compact_labels_keep_counts_and_full_accessible_text(self):
        domain = "very-long-domain-" + "界" * 280 + "<&end"
        status = "future-status-" + "W" * 300 + "<&tail"
        graph = {"nodes": [conjecture("a", status, domain)], "edges": []}
        pipeline = ET.fromstring(figure_pipeline(graph))
        outcomes = ET.fromstring(figure_outcomes(graph))
        width = int(pipeline.get("width"))
        for rect in pipeline.iter(NS + "rect"):
            if rect.get("rx") == "15":
                self.assertLessEqual(float(rect.get("x")) + float(rect.get("width")), width - 40)
        compact = [n for n in pipeline.iter(NS + "text")
                   if n.get("aria-label") == f"1 unrecognized: {status}"]
        self.assertEqual(len(compact), 1)
        self.assertTrue(compact[0].text.startswith("1 unrecognized:"))
        self.assertIn("…", compact[0].text)
        self.assertEqual(compact[0].find(NS+"title").text, f"1 unrecognized: {status}")
        exact = {n.get("aria-label"): n for n in outcomes.iter(NS+"text") if n.get("aria-label")}
        self.assertIn(domain, exact)
        self.assertIn(f"unrecognized: {status}: 1", exact)
        self.assertTrue(exact[f"unrecognized: {status}: 1"].text.endswith(": 1"))
        self.assertEqual(exact[domain].find(NS+"title").text, domain)

    def test_narrow_outcome_segments_keep_exact_counts_without_overlap(self):
        graph = {"nodes": [conjecture(str(i), "proposed", "sample")
                           for i in range(1200)] +
                          [conjecture("minor", "refuted", "sample")], "edges": []}
        svg = ET.fromstring(figure_outcomes(graph))
        segments = {r.get("aria-label"): r for r in svg.iter(NS+"rect")
                    if r.get("aria-label")}
        for label in ("sample · proposed: 1200", "sample · refuted (kernel certificate): 1"):
            self.assertIn(label, segments)
            self.assertEqual(segments[label].find(NS+"title").text, label)
        # A subpixel bar cannot accommodate its count label. Its exact
        # count still appears in the accessible label and legend.
        self.assertLess(float(segments["sample · refuted (kernel certificate): 1"].get("width")), 1)
        self.assertNotIn("1", labels(ET.tostring(svg)))
        self.assertIn("1200", labels(ET.tostring(svg)))
        self.assertIn("1201", labels(ET.tostring(svg)))
        self.assertIn("refuted (kernel certificate): 1", labels(ET.tostring(svg)))

    def test_sparse_outcome_inventory_counts_once_and_preserves_every_segment(self):
        # A distinct domain and future status on almost every node used to
        # require repeated scans over every unrelated domain/status pair.
        nodes = [conjecture(f"n{i}", f"future-{i:04}", f"domain-{i:04}")
                 for i in range(768)]
        nodes.extend(conjecture(f"extra{i}", "proposed", f"domain-{i:04}")
                     for i in range(0, 768, 3))
        nodes.extend([
            conjecture("missing-domain", "open"),
            conjecture("empty-domain", "open", ""),
            {"id": "library", "kind": "theorem", "status": "formally_verified",
             "domain": "unrelated"},
        ])
        graph = {"nodes": nodes, "edges": []}
        with mock.patch("render_figures.domain", wraps=domain) as lookup:
            rendered = figure_outcomes(graph)
            self.assertEqual(lookup.call_count, len(nodes)-1)
        svg = ET.fromstring(rendered)
        segments = [r.get("aria-label") for r in svg.iter(NS+"rect")
                    if r.get("aria-label")]
        expected = []
        for i in range(0,768,3):
            expected.extend((f"domain-{i:04} · proposed: 1",
                             f"domain-{i:04} · unrecognized: future-{i:04}: 1"))
        expected.append("unknown · open: 2")
        expected.extend(f"domain-{i:04} · unrecognized: future-{i:04}: 1"
                        for i in range(768) if i % 3)
        self.assertEqual(segments, expected)
        legend = {n.get("aria-label") or n.text for n in svg.iter(NS+"text")}
        self.assertIn("proposed: 256", legend)
        self.assertIn("open: 2", legend)
        self.assertIn("kernel-verified: 0", legend)
        self.assertIn("refuted (kernel certificate): 0", legend)
        self.assertIn("inconclusive: 0", legend)
        for i in range(768):
            self.assertIn(f"unrecognized: future-{i:04}: 1", legend)
        self.assertFalse(any("unrelated" in seg for seg in segments))
        shuffled = nodes[:]
        random.Random(45103).shuffle(shuffled)
        self.assertEqual(figure_outcomes({"nodes": shuffled, "edges": []}), rendered)

    def test_outcome_totals_and_status_order_with_tied_domains(self):
        nodes = [
            conjecture("1", "future-z", "b"),
            conjecture("2", "refuted", "b"),
            conjecture("3", "proposed", "a"),
            conjecture("4", "formally_verified", "a"),
            conjecture("5", "future-a", "largest"),
            conjecture("6", "future-z", "largest"),
            conjecture("7", "future-a", "largest"),
            conjecture("8", "open", "largest"),
        ]
        svg = ET.fromstring(figure_outcomes({"nodes": nodes, "edges": []}))
        rects = [r for r in svg.iter(NS+"rect") if r.get("aria-label")]
        self.assertEqual([r.get("aria-label") for r in rects], [
            "largest · open: 1", "largest · unrecognized: future-a: 2",
            "largest · unrecognized: future-z: 1",
            "a · kernel-verified: 1", "a · proposed: 1",
            "b · refuted (kernel certificate): 1", "b · unrecognized: future-z: 1",
        ])
        self.assertEqual([float(r.get("x")) for r in rects],
                         [230.,442.5,867.5,230.,442.5,230.,442.5])
        self.assertEqual([int(r.get("y")) for r in rects],
                         [124,124,124,178,178,232,232])
        self.assertIn("unrecognized: future-z: 2", labels(ET.tostring(svg)))
        self.assertIn("unrecognized: future-a: 2", labels(ET.tostring(svg)))

    def test_long_dag_labels_stay_inside_compact_boxes(self):
        root = conjecture("conj:graph-root", "formally_verified", "graph_theory")
        name = "long-name-" + "M" * 300 + "<&end"
        strategy = "recorded-method-" + "x" * 300
        dep = {"id": "thm:external", "kind": "theorem", "status": "formally_verified",
               "metadata": {"proof_name": name}}
        proof = {"id": "proof:thm:external", "kind": "proof", "metadata": {"strategy": strategy}}
        graph = {"nodes": [root, dep, proof], "edges": [
            {"from": root["id"], "to": dep["id"], "relation": "depends_on"}]}
        svg = ET.fromstring(figure_dag(graph))
        exact = {n.get("aria-label"): n for n in svg.iter(NS+"text") if n.get("aria-label")}
        for label in (name, f"recorded verified · {strategy}"):
            self.assertIn(label, exact)
            self.assertIn("…", exact[label].text)
            self.assertEqual(exact[label].find(NS+"title").text, label)
        self.assertIn("root", labels(ET.tostring(svg)))
        self.assertEqual(len(list(svg.iter(NS+"line"))), 1)

    def test_empty_snapshot_renders_all_panels(self):
        graph = {"nodes": [], "edges": []}
        self.assertIn("0 conjectures", labels(figure_pipeline(graph)))
        self.assertIn("No recorded conjectures", labels(figure_outcomes(graph)))
        self.assertIn("No verified graph-theory results", labels(figure_dag(graph)))
        self.assertIn("No recorded certified graph counterexample",
                      labels(figure_counterexample(graph)))

    def test_missing_or_unverified_certificate_is_not_a_refutation_figure(self):
        target = conjecture("conj:graph-example", "inconclusive", "graph_theory")
        witness = {"id": "ce:conj:graph-example", "kind": "counterexample",
                   "domain": "graph_theory", "metadata": {
                       "lean_verified": True,
                       "witness": {"vertices": "1", "edges": "[(0, 0)]"},
                   }}
        cert = {"id": "thm:conj:graph-example-refutation",
                "kind": "theorem", "status": "formally_verified",
                "metadata": {"axioms": ["propext"]}}
        graph = {"nodes": [target, witness], "edges": []}
        empty = "No recorded certified graph counterexample"
        self.assertIn(empty, labels(figure_counterexample(graph)))
        target["status"] = "refuted"
        self.assertIn(empty, labels(figure_counterexample(graph)))
        graph["nodes"].append(cert)
        cert["status"] = "proposed"
        self.assertIn(empty, labels(figure_counterexample(graph)))
        cert["status"] = "formally_verified"
        witness["metadata"]["lean_verified"] = False
        self.assertIn(empty, labels(figure_counterexample(graph)))
        witness["metadata"]["lean_verified"] = True
        saved = witness["metadata"]["witness"]
        witness["metadata"]["witness"] = {}
        self.assertIn(empty, labels(figure_counterexample(graph)))
        witness["metadata"]["witness"] = {"witness": saved}
        result = labels(figure_counterexample(graph))
        self.assertIn("recorded refutation · axioms propext", result)
        self.assertIn("A < B & C", result)
        self.assertNotIn(empty, result)

    def counterexample_graph(self, key="a", vertices="2", edges="[(0, 1)]"):
        target = conjecture("conj:graph-"+key, "refuted", "graph_theory")
        witness = {"id": "ce:"+target["id"], "kind": "counterexample",
                   "domain": "graph_theory", "metadata": {
                       "lean_verified": True,
                       "witness": {"vertices": vertices, "edges": edges},
                   }}
        cert = {"id": "thm:"+target["id"]+"-refutation",
                "kind": "theorem", "status": "formally_verified",
                "metadata": {"axioms": ["propext"]}}
        return {"nodes": [target, witness, cert], "edges": []}

    def test_malformed_witness_is_not_drawn(self):
        for vertices, edges in (
                ("2", "not a list"), ("2", "null"), ("2", "[1]"),
                ("2", "[(0, 1, 0)]"), ("2", "[(0, -1)]"),
                ("2", "[(0, 2)]"), ("2", "[(false, 0)]"),
                ("2", "[(1.0, 0)]"), ("2", '[["0", 1]]'),
                ("-1", "[]"), (True, "[]"), (2.5, "[]"),
                ("2.0", "[]"), (None, "[]"), ("0", "[(0, 0)]"),
                ("9"*5000, "[]"), ("2", "["*2000+"0"+"]"*2000)):
            with self.subTest(vertices=str(vertices)[:20], edges=edges[:40]):
                graph = self.counterexample_graph(vertices=vertices, edges=edges)
                svg = figure_counterexample(graph)
                self.assertIn("Invalid recorded graph witness", labels(svg))
                self.assertNotIn("A < B & C", labels(svg))
                self.assertEqual(len(list(ET.fromstring(svg).iter(NS+"circle"))), 0)

    def test_unambiguous_target_and_certificate_are_required(self):
        graph = self.counterexample_graph()
        graph["nodes"] += [dict(graph["nodes"][2])]
        self.assertIn("Duplicate recorded node IDs", labels(figure_counterexample(graph)))
        graph["nodes"].pop()
        graph["nodes"][0]["kind"] = "theorem"
        self.assertIn("No recorded certified graph counterexample", labels(figure_counterexample(graph)))
        graph["nodes"][0]["kind"] = "conjecture"
        graph["nodes"][0]["domain"] = "arithmetic"
        self.assertIn("No recorded certified graph counterexample", labels(figure_counterexample(graph)))

    def test_valid_record_selected_when_earlier_witness_is_malformed(self):
        graph = self.counterexample_graph("a", "1", "[(0, -1)]")
        valid = self.counterexample_graph("b", "2", "[(0, 1)]")
        valid["nodes"][0]["statement"] = "valid recorded statement"
        graph["nodes"].extend(valid["nodes"])
        svg = figure_counterexample(graph)
        self.assertIn("valid recorded statement", labels(svg))
        self.assertNotIn("Invalid recorded graph witness", labels(svg))
        graph["nodes"].reverse()
        self.assertEqual(figure_counterexample(graph), svg)

    def test_large_valid_witness_reports_counts_without_out_of_panel_geometry(self):
        for n, edges in ((4,"[(0, 3)]"), (1,"["+", ".join(["(0, 0)"]*100)+"]"),
                         (1_000_000_000,"[]"), (2,"[(0, 1), (1, 0)]"), (3,"[(0, 2)]")):
            graph = self.counterexample_graph(vertices=str(n), edges=edges)
            svg = figure_counterexample(graph)
            text = labels(svg)
            self.assertIn("Witness drawing omitted", text)
            self.assertTrue(any(label.startswith(f"{n} vert") for label in text))
            self.assertIn("recorded refutation · axioms propext", text)
            self.assertEqual(len(list(ET.fromstring(svg).iter(NS+"circle"))), 0)

    def test_long_counterexample_facts_wrap_and_preserve_full_labels(self):
        graph = self.counterexample_graph(vertices="9"*240, edges="[]")
        target, witness, cert = graph["nodes"]
        statement = "Recorded statement " + "界"*300 + " <& tail"
        lean = "term_" + "W"*250 + " <& result"
        condition = "condition_" + "W"*240
        invariant = "measure_" + "界"*250
        phase = "phase_" + "W"*210
        axiom = "axiom_" + "M"*280 + "<&"
        target["statement"] = statement
        target["lean_statement"] = lean
        target["metadata"] = {"conjecture": {"training_instances": 37},
                              "search": {"examined": 17, "failing_condition": condition,
                                         "invariants": {invariant: 42}}}
        witness["metadata"]["witness"]["phase"] = phase
        cert["metadata"]["axioms"] = [axiom]
        original = json.dumps(graph, sort_keys=True, ensure_ascii=False)
        svg = ET.fromstring(figure_counterexample(graph))
        self.assertEqual(json.dumps(graph, sort_keys=True, ensure_ascii=False), original)
        full = {node.get("aria-label"): node for node in svg.iter(NS+"g")
                if node.get("aria-label")}
        for wanted in (statement, lean, f"violates  {condition}", f"{invariant} = 42",
                       f"recorded refutation · axioms {axiom}",
                       f"found after 17 edge lists in the {phase} phase",
                       f"n = {'9'*240}, edge records = 0"):
            self.assertIn(wanted, full)
            group = full[wanted]
            self.assertEqual(group.find(NS+"title").text, wanted)
            lines = list(group.iter(NS+"text"))
            self.assertGreater(len(lines), 1)
            self.assertEqual("".join("".join(line.text.split()) for line in lines),
                             "".join(wanted.split()))
        positions = []
        for node in svg.iter(NS+"text"):
            x, y = float(node.get("x")), float(node.get("y"))
            if x == 510:
                self.assertLessEqual(text_width(node.text, float(node.get("font-size"))), 640+1e-8)
                positions.append(y)
        self.assertEqual(positions, sorted(set(positions)))
        self.assertGreater(int(svg.get("height")), 540)
        self.assertLess(positions[-1], int(svg.get("height"))-20)
        caption = next(n for n in svg.iter(NS+"text") if n.get("y") == "470.0")
        wanted = f"{'9'*240} vertices · 0 edges (0 loops)"
        self.assertEqual(caption.get("aria-label"), wanted)
        self.assertEqual(caption.find(NS+"title").text, wanted)
        self.assertLessEqual(text_width(caption.text, 15), 390)

    def test_counterexample_wrapping_is_deterministic_and_cli_parseable(self):
        graph = self.counterexample_graph()
        target, _, cert = graph["nodes"]
        target["statement"] = ("alpha beta " * 120) + "wide" + "界"*150
        target["lean_statement"] = "formula_" + "M"*180
        cert["metadata"]["axioms"] = ["a"*240, "b<&"*100]
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            data = root/"graph.json"
            results = []
            for i, seed in enumerate(("1", "987")):
                data.write_text(json.dumps(graph), encoding="utf-8")
                out = root/str(i)
                subprocess.run([sys.executable, str(HERE/"render_figures.py"),
                                "--graph", str(data), "--out", str(out)],
                               check=True, capture_output=True,
                               env={**os.environ, "PYTHONHASHSEED": seed})
                files = list(out.glob("*.svg"))
                self.assertEqual(len(files), 4)
                for path in files:
                    ET.parse(path)
                results.append((out/"counterexample.svg").read_bytes())
                graph["nodes"].reverse()
            self.assertEqual(results[0], results[1])
            root_svg = ET.fromstring(results[0])
            self.assertGreater(len(list(root_svg.iter(NS+"g"))), 2)
            self.assertEqual(len(list(root_svg.iter(NS+"circle"))), 2)
            self.assertIn("Axioms".lower(), results[0].decode().lower())

    def test_cli_preserves_other_panels_for_malformed_record(self):
        graph = self.counterexample_graph(vertices="2", edges="[(0, -1)]")
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            data = root/"graph.json"
            data.write_text(json.dumps(graph), encoding="utf-8")
            out = root/"figures"
            subprocess.run([sys.executable, str(HERE/"render_figures.py"),
                            "--graph", str(data), "--out", str(out)],
                           check=True, capture_output=True)
            files = list(out.glob("*.svg"))
            self.assertEqual(len(files), 4)
            self.assertIn("Invalid recorded graph witness", labels((out/"counterexample.svg").read_bytes()))
            for svg in files:
                ET.parse(svg)

    def test_cli_writes_four_parseable_files_and_dag_bytes_are_stable(self):
        nodes = [
            conjecture("conj:graph-a", "formally_verified", "graph_theory"),
            conjecture("conj:graph-b", "formally_verified", "graph_theory"),
            {"id": "thm:one", "kind": "theorem", "metadata": {"trusted_file": True}},
            {"id": "thm:two", "kind": "theorem", "metadata": {"trusted_file": True}},
        ]
        edges = [{"from": a, "to": b, "relation": "depends_on"} for a, b in [
            ("conj:graph-a", "thm:one"), ("conj:graph-a", "thm:two"),
            ("conj:graph-b", "thm:two"),
        ]]
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            data = root / "graph.json"
            results = []
            for run, seed in enumerate(("1", "123", "987")):
                data.write_text(json.dumps({"nodes": nodes, "edges": edges}), encoding="utf-8")
                out = root / str(run)
                subprocess.run([sys.executable, str(HERE / "render_figures.py"),
                                "--graph", str(data), "--out", str(out)],
                               check=True, capture_output=True,
                               env={**os.environ, "PYTHONHASHSEED": seed})
                files = {f.name: f.read_bytes() for f in out.glob("*.svg")}
                self.assertEqual(set(files), {"pipeline.svg", "outcomes.svg",
                                              "graph-theory-dag.svg", "counterexample.svg"})
                for svg in files.values():
                    ET.fromstring(svg)
                results.append(files)
                nodes.reverse()
                edges.reverse()
            self.assertEqual(results[0], results[1])
            self.assertEqual(results[0], results[2])
            self.assertIn("library, hand-written",
                          labels(results[0]["graph-theory-dag.svg"]))

    def test_dag_status_and_axiom_labels_follow_recorded_nodes(self):
        nodes = [
            conjecture("conj:graph-root", "formally_verified", "graph_theory"),
            conjecture("open-node", "open", "graph_theory"),
            conjecture("refuted-node", "refuted", "graph_theory"),
            {"id": "thm:external", "kind": "theorem", "status": "formally_verified"},
            {"id": "thm:unknown", "kind": "theorem"},
            {"id": "thm:library", "kind": "theorem", "metadata": {"trusted_file": True}},
            {"id": "ax:propext", "kind": "axiom"},
        ]
        edges = [{"from": nodes[0]["id"], "to": n["id"], "relation": "depends_on"}
                 for n in nodes[1:]]
        svg = ET.fromstring(figure_dag({"nodes": nodes, "edges": edges}))
        # The box and its two labels are emitted consecutively.
        boxes = {}
        children = list(svg)
        for i, element in enumerate(children[:-2]):
            if element.tag == NS + "rect" and element.get("stroke-width") == "2":
                boxes[children[i+1].text] = (element.get("stroke"), children[i+2].text)
        self.assertEqual(boxes["root"], ("#4CC9C0", "recorded verified"))
        self.assertEqual(boxes["open-node"], ("#93A1B0", "recorded: open"))
        self.assertEqual(boxes["refuted-node"], ("#F0605A", "recorded: refuted"))
        self.assertEqual(boxes["thm:external"], ("#4CC9C0", "recorded verified"))
        self.assertEqual(boxes["thm:unknown"], ("#93A1B0", "status not recorded"))
        self.assertEqual(boxes["thm:library"], ("#E8A33D", "library, hand-written"))
        self.assertEqual(boxes["propext"], ("#93A1B0", "Lean axiom (recorded)"))
        self.assertNotIn("Classical.choice", labels(ET.tostring(svg)))
        self.assertFalse(any("discovered" in text for _, text in boxes.values()))

    def test_dag_refuses_ambiguous_or_dangling_endpoints(self):
        root = conjecture("conj:graph-root", "formally_verified", "graph_theory")
        dependency = {"id": "dep", "kind": "theorem"}
        edge = {"from": root["id"], "to": dependency["id"], "relation": "depends_on"}
        duplicate = {"id": "dep", "kind": "axiom"}
        result = labels(figure_dag({"nodes": [root, dependency, duplicate], "edges": [edge]}))
        self.assertIn("Duplicate recorded node IDs", result)
        result = labels(figure_dag({"nodes": [root], "edges": [edge]}))
        self.assertIn("Missing recorded dependency endpoint", result)
        self.assertNotIn("root", result)
        # An unrelated edge outside the displayed dependency subgraph
        # does not create an inferred dependency for this result.
        unrelated = {"from": "other", "to": "absent", "relation": "depends_on"}
        good = labels(figure_dag({"nodes": [root, dependency], "edges": [edge, unrelated]}))
        self.assertIn("root", good)
        self.assertIn("dep", good)

    def test_reachable_cycles_render_a_diagnostic_instead_of_recursing(self):
        root = conjecture("conj:graph-root", "formally_verified", "graph_theory")
        dep = {"id": "dep", "kind": "theorem"}
        for pairs in (((root["id"], root["id"]),),
                      ((root["id"], dep["id"]), (dep["id"], root["id"]))):
            graph = {"nodes": [root, dep], "edges": [
                {"from": a, "to": b, "relation": "depends_on"} for a, b in pairs]}
            result = labels(figure_dag(graph))
            self.assertIn("Recorded dependencies contain a cycle", result)
            self.assertNotIn("root", result)
        with tempfile.TemporaryDirectory() as tmp:
            directory = pathlib.Path(tmp)
            data = directory / "graph.json"
            data.write_text(json.dumps(graph), encoding="utf-8")
            out = directory / "figures"
            subprocess.run([sys.executable, str(HERE / "render_figures.py"),
                            "--graph", str(data), "--out", str(out)],
                           check=True, capture_output=True)
            self.assertEqual(len(list(out.glob("*.svg"))), 4)
            self.assertIn("Recorded dependencies contain a cycle",
                          labels((out / "graph-theory-dag.svg").read_bytes()))
            for svg in out.glob("*.svg"):
                ET.parse(svg)

    def test_long_chain_uses_iterative_layering(self):
        root = conjecture("conj:graph-root", "formally_verified", "graph_theory")
        ids = [root["id"]] + [f"thm:{i:04d}" for i in range(1500)]
        nodes = [root] + [{"id": name, "kind": "theorem"} for name in ids[1:]]
        edges = [{"from": a, "to": b, "relation": "depends_on"}
                 for a, b in zip(ids, ids[1:])]
        svg = ET.fromstring(figure_dag({"nodes": nodes, "edges": edges}))
        text_positions = {node.text: float(node.get("y")) for node in svg.iter(NS + "text")}
        positions = [text_positions["root"]] + [text_positions[name] for name in ids[1:]]
        self.assertEqual(len(positions), 1501)
        self.assertTrue(all(b > a for a, b in zip(positions, positions[1:])))
        self.assertEqual(len(list(svg.iter(NS + "line"))), 1500)

    def test_dag_uses_longest_parent_path_and_deduplicates_edges(self):
        root = conjecture("conj:graph-root", "formally_verified", "graph_theory")
        nodes = [root] + [{"id": name, "kind": "theorem"} for name in ("left", "right", "leaf")]
        pairs = [(root["id"], "left"), (root["id"], "right"), ("left", "right"),
                 ("left", "leaf"), ("right", "leaf"), ("right", "leaf")]
        edges = [{"from": a, "to": b, "relation": "depends_on"} for a, b in pairs]
        svg = ET.fromstring(figure_dag({"nodes": nodes, "edges": edges}))
        positions = {node.text: float(node.get("y")) for node in svg.iter(NS + "text")}
        self.assertEqual(positions["left"]-positions["root"], 128)
        self.assertEqual(positions["right"]-positions["root"], 256)
        self.assertEqual(positions["leaf"]-positions["root"], 384)
        self.assertEqual(len(list(svg.iter(NS + "line"))), 5)

    def test_cli_rejects_ambiguous_snapshot_before_replacing_reports(self):
        node = conjecture("a", "proposed", "arithmetic")
        valid = {"nodes": [node], "edges": []}
        bad_graphs = [
            None, [], {}, {"nodes": {}, "edges": []},
            {"nodes": [], "edges": {}},
            {"nodes": [False], "edges": []},
            {"nodes": [dict(node, id=None)], "edges": []},
            {"nodes": [dict(node, id="")], "edges": []},
            {"nodes": [dict(node, kind=[])], "edges": []},
            {"nodes": [dict(node, status=False)], "edges": []},
            {"nodes": [dict(node, status="")], "edges": []},
            {"nodes": [dict(node, domain={})], "edges": []},
            {"nodes": [dict(node, metadata=None)], "edges": []},
            {"nodes": [node, dict(node, status="refuted")], "edges": []},
            {"nodes": [node], "edges": [None]},
            {"nodes": [node], "edges": [{"from": "a", "to": 1, "relation": "depends_on"}]},
            {"nodes": [node], "edges": [{"from": "a", "to": "b"}]},
            {"nodes": [dict(node, metadata={"proof_search": {"attempts": "abc"}})], "edges": []},
            {"nodes": [dict(node, metadata={"proof_search_round2": [None]})], "edges": []},
            {"nodes": [dict(node, metadata={"formalization": None})], "edges": []},
            {"nodes": [dict(node, metadata={"refutation_certificate": False})], "edges": []},
            {"nodes": [dict(node, status="future\u0000")], "edges": []},
            {"nodes": [dict(node, status="future\ud800")], "edges": []},
            {"nodes": [dict(node, status="formally_verified", domain="graph_theory",
                            metadata={"proof_name": []})], "edges": []},
        ]
        malformed = [json.dumps(g) for g in bad_graphs] + [
            '{"nodes": [], "nodes": [], "edges": []}',
            '{"nodes": [{"id":"a","kind":"conjecture","status":"proposed","status":"refuted"}],"edges":[]}',
            '{"nodes": [{"id":"a","kind":"theorem","metadata":{"trusted_file":false,"trusted_file":true}}],"edges":[]}',
            '{"nodes": [], "edges": [], "other": NaN}',
            '{"nodes": [], "edges": [], "other": Infinity}',
            '{"nodes": [], "edges": [], "other": 1e999}',
            '{"nodes": [], "edges":',
        ]
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            data = root/"graph.json"
            out = root/"figures"
            args = [sys.executable, str(HERE/"render_figures.py"),
                    "--graph", str(data), "--out", str(out)]
            data.write_text(json.dumps(valid), encoding="utf-8")
            subprocess.run(args, check=True, capture_output=True)
            before = {p.name: p.read_bytes() for p in out.glob("*.svg")}
            self.assertEqual(len(before), 4)
            for raw in malformed:
                with self.subTest(raw=raw[:160]):
                    data.write_text(raw, encoding="utf-8")
                    result = subprocess.run(args, capture_output=True)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn(b"invalid snapshot", result.stderr)
                    self.assertNotIn(b"Traceback", result.stderr)
                    self.assertEqual({p.name: p.read_bytes() for p in out.glob("*.svg")}, before)
            # Invalid input must not even create a new output directory.
            new = root/"new"
            args[-1] = str(new)
            data.write_text(malformed[0], encoding="utf-8")
            self.assertNotEqual(subprocess.run(args, capture_output=True).returncode, 0)
            self.assertFalse(new.exists())

    def test_cli_preserves_valid_partial_record_counts(self):
        node = conjecture("a", "future<&", None)
        node["metadata"] = {"formalization": {"result": "recorded"},
                            "proof_search": {"attempts": [{"one": 1}, {"two": 2}]},
                            "proof_search_round2": [{"three": 3}]}
        graph = {"nodes": [node, {"id": "lib", "kind": "theorem"}],
                 "edges": [{"from": "missing", "to": "outside", "relation": "depends_on"}]}
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            data = root/"graph.json"
            data.write_text(json.dumps(graph), encoding="utf-8")
            out = root/"figures"
            subprocess.run([sys.executable, str(HERE/"render_figures.py"),
                            "--graph", str(data), "--out", str(out)],
                           check=True, capture_output=True)
            pipeline = labels((out/"pipeline.svg").read_bytes())
            self.assertIn("4 kernel checks", pipeline)
            self.assertIn("1 unrecognized: future<&", pipeline)
            self.assertIn("unknown", labels((out/"outcomes.svg").read_bytes()))
            for svg in out.glob("*.svg"):
                ET.parse(svg)

    def test_check_cli_exact_bytes_and_no_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            data, out = root/"graph.json", root/"figures"
            data.write_text(json.dumps({"nodes": [conjecture("a", "open", "sample")],
                                        "edges": []}), encoding="utf-8")
            args = [sys.executable, str(HERE/"render_figures.py"),
                    "--graph", str(data), "--out", str(out)]
            subprocess.run(args, check=True, capture_output=True)
            files = sorted(out.glob("*.svg"))
            for path in files:
                path.chmod(0o444)
            before = {p.name: (p.read_bytes(), p.stat().st_ino,
                               p.stat().st_mtime_ns, p.stat().st_mode) for p in files}
            result = subprocess.run(args+["--check"], check=True, capture_output=True)
            self.assertEqual(result.stdout.strip(), b"checked 4 figures (exact bytes)")
            self.assertEqual(result.stderr, b"")
            self.assertEqual({p.name: (p.read_bytes(), p.stat().st_ino,
                                     p.stat().st_mtime_ns, p.stat().st_mode) for p in files}, before)
            self.assertEqual(set(out.iterdir()), set(files))

    def test_check_cli_rejects_missing_or_different_without_publishing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            data, out = root/"graph.json", root/"figures"
            data.write_text('{"nodes":[],"edges":[]}', encoding="utf-8")
            args = [sys.executable, str(HERE/"render_figures.py"),
                    "--graph", str(data), "--out", str(out)]
            result = subprocess.run(args+["--check"], capture_output=True)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, b"")
            self.assertFalse(out.exists())
            subprocess.run(args, check=True, capture_output=True)
            late = out/"counterexample.svg"
            original = late.read_bytes()
            for corrupted in (original[:-1], original[:-1]+b"!", b"x"*1000000, None):
                if corrupted is None:
                    late.unlink()
                else:
                    late.write_bytes(corrupted)
                before = {p.name: p.read_bytes() for p in out.iterdir()}
                result = subprocess.run(args+["--check"], capture_output=True)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, b"")
                self.assertIn(b"cannot check figures", result.stderr)
                self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, before)
            if os.name == "posix":
                target = root/"external.svg"
                target.write_bytes(original)
                late.symlink_to(target)
                result = subprocess.run(args+["--check"], capture_output=True)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, b"")
                self.assertTrue(late.is_symlink())
                self.assertEqual(target.read_bytes(), original)

    def test_check_rejects_earlier_file_changed_during_later_read(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            source, out = root/"graph.json", root/"figures"
            source.write_bytes(b'{"nodes":[],"edges":[]}')
            out.mkdir()
            encoded = {"first.svg": b"first", "last.svg": b"last"}
            for name, data in encoded.items():
                (out/name).write_bytes(data)
            def change_earlier(path, **kwargs):
                result = read_snapshot(path, **kwargs)
                if path.name == "last.svg":
                    (out/"first.svg").write_bytes(b"other")
                return result
            with mock.patch("render_figures.read_snapshot", side_effect=change_earlier):
                with self.assertRaisesRegex(OSError, "changed"):
                    check_figures(out, encoded, source, source_stat=source.stat())
            self.assertEqual((out/"first.svg").read_bytes(), b"other")
            self.assertEqual((out/"last.svg").read_bytes(), b"last")

    def test_cli_preflights_every_destination_and_refuses_input_alias(self):
        names = ("pipeline.svg", "outcomes.svg", "graph-theory-dag.svg", "counterexample.svg")
        graph = {"nodes": [], "edges": []}
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            data = root/"graph.json"
            data.write_text(json.dumps(graph), encoding="utf-8")
            out = root/"figures"
            out.mkdir()
            for name in names[:-1]:
                (out/name).write_bytes(b"old "+name.encode())
            before = {p.name: p.read_bytes() for p in out.iterdir()}
            late = out/names[-1]
            args = [sys.executable, str(HERE/"render_figures.py"),
                    "--graph", str(data), "--out", str(out)]
            for kind in ("directory", "readonly", "symlink", "dangling"):
                if kind in ("symlink", "dangling") and os.name != "posix":
                    continue
                with self.subTest(kind=kind):
                    if kind == "directory":
                        late.mkdir()
                        (late/"keep").write_bytes(b"keep")
                    elif kind == "readonly":
                        late.write_bytes(b"read-only")
                        late.chmod(0o444)
                    else:
                        late.symlink_to(data if kind == "symlink" else root/"missing")
                    result = subprocess.run(args, capture_output=True)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn(b"cannot publish figures", result.stderr)
                    self.assertNotIn(b"Traceback", result.stderr)
                    self.assertEqual({name: (out/name).read_bytes() for name in before}, before)
                    self.assertFalse(any(out.glob(".figures-*")))
                    if kind == "directory":
                        self.assertEqual((late/"keep").read_bytes(), b"keep")
                        (late/"keep").unlink()
                        late.rmdir()
                    else:
                        if kind == "readonly":
                            self.assertEqual(late.read_bytes(), b"read-only")
                            late.chmod(0o644)
                        else:
                            self.assertTrue(late.is_symlink())
                        late.unlink()
            if os.name == "posix":
                os.link(data, late)
                result = subprocess.run(args, capture_output=True)
                self.assertEqual(result.returncode, 2)
                self.assertIn(b"aliases the input snapshot", result.stderr)
                late.unlink()
            # A syntactically valid graph named like a report is still input.
            late.write_text(json.dumps(graph), encoding="utf-8")
            snapshot = late.read_bytes()
            args[3] = str(late)
            result = subprocess.run(args, capture_output=True)
            self.assertEqual(result.returncode, 2)
            self.assertIn(b"aliases the input snapshot", result.stderr)
            self.assertEqual(late.read_bytes(), snapshot)
            self.assertEqual({name: (out/name).read_bytes() for name in before}, before)
            self.assertEqual(data.read_text(encoding="utf-8"), json.dumps(graph))
            self.assertEqual(set(p.name for p in out.iterdir()), set(names))

    def test_stages_complete_set_before_publication_and_preserves_modes(self):
        # The publication helper receives inert, already validated byte fixtures.
        names = ("one.svg", "two.svg", "three.svg", "four.svg")
        encoded = {name: b"new "+name.encode() for name in names}
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            source = root/"graph.json"
            source.write_bytes(b"source")
            out = root/"out"
            out.mkdir()
            for name in names:
                (out/name).write_bytes(b"old "+name.encode())
            if os.name == "posix":
                (out/names[0]).chmod(0o600)
            before = {p.name: p.read_bytes() for p in out.iterdir()}
            write = pathlib.Path.write_bytes

            def fail_late(path, stream, data):
                # New data may exist only inside the private stage, never
                # at a report path before all writes finish.
                self.assertEqual({name: (out/name).read_bytes() for name in before}, before)
                if path.name == names[-1]:
                    stream.write(data[:2])
                    raise OSError("injected late stage write")
                return stream.write(data)

            with mock.patch("render_figures._write_stage_data", fail_late):
                with self.assertRaisesRegex(OSError, "injected late stage write"):
                    publish_figures(out, encoded, source)
            self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, before)

            def short_late(path, stream, data):
                return stream.write(data[:-1] if path.name == names[-1] else data)
            with mock.patch("render_figures._write_stage_data", short_late):
                with self.assertRaisesRegex(OSError, "short write"):
                    publish_figures(out, encoded, source)
            self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, before)

            # A changed last target is detected before any replacement.
            def change_late(path, stream, data):
                size = stream.write(data)
                if path.name == names[-1]:
                    write(out/names[-1], b"changed while staging")
                return size
            with mock.patch("render_figures._write_stage_data", change_late):
                with self.assertRaisesRegex(OSError, "changed while staging"):
                    publish_figures(out, encoded, source)
            before[names[-1]] = b"changed while staging"
            self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, before)
            publish_figures(out, encoded, source)
            self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, encoded)
            if os.name == "posix":
                self.assertEqual(stat.S_IMODE((out/names[0]).stat().st_mode), 0o600)
            self.assertEqual(source.read_bytes(), b"source")

    def test_late_rename_failure_reports_partial_publication_and_cleans_stage(self):
        names = ("one.svg", "two.svg", "three.svg", "four.svg")
        encoded = {name: b"new "+name.encode() for name in names}
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            source = root/"graph.json"
            source.write_bytes(b"source")
            out = root/"out"
            out.mkdir()
            for name in names:
                (out/name).write_bytes(b"old "+name.encode())
            replace = os.replace
            def fail_replace(stage, path):
                if path.name == names[2]:
                    raise OSError("injected rename failure")
                return replace(stage, path)
            with mock.patch("render_figures.os.replace", fail_replace):
                with self.assertRaisesRegex(OSError, "already published: one.svg, two.svg"):
                    publish_figures(out, encoded, source)
            for i, name in enumerate(names):
                self.assertEqual((out/name).read_bytes(),
                                 (b"new " if i<2 else b"old ")+name.encode())
            self.assertEqual(set(p.name for p in out.iterdir()), set(names))
            self.assertEqual(source.read_bytes(), b"source")

    @unittest.skipUnless(os.name == "posix", "requires POSIX directory and link semantics")
    def test_substituted_staging_file_or_directory_is_not_published_or_removed(self):
        names = ("one.svg", "two.svg")
        encoded = {name: b"new " + name.encode() for name in names}
        for change in ("file", "missing", "directory"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                source = root / "graph.json"
                source.write_bytes(b"source")
                out = root / "out"
                out.mkdir()
                old = {name: b"old " + name.encode() for name in names}
                for name, data in old.items():
                    (out / name).write_bytes(data)
                stage_path = []
                def mutate(path, stream, data):
                    count = stream.write(data)
                    if path.name == names[-1]:
                        stage = path.parent
                        stage_path.append(stage)
                        if change == "directory":
                            stage.rename(root / "moved")
                            stage.mkdir()
                            (stage / names[0]).write_bytes(b"foreign")
                        elif change == "file":
                            foreign = root / "foreign"
                            foreign.write_bytes(b"foreign")
                            os.replace(foreign, stage / names[0])
                        else:
                            (stage / names[0]).unlink()
                    return count
                with mock.patch("render_figures._write_stage_data", mutate):
                    with self.assertRaisesRegex(OSError, "stage(d figure| directory) changed"):
                        publish_figures(out, encoded, source)
                self.assertEqual({name: (out / name).read_bytes() for name in old}, old)
                stage = stage_path[0]
                if change == "directory":
                    self.assertEqual((stage / names[0]).read_bytes(), b"foreign")
                    self.assertEqual((root / "moved" / names[0]).read_bytes(), encoded[names[0]])
                elif change == "file":
                    self.assertEqual({p.name: p.read_bytes() for p in stage.iterdir()},
                                     {names[0]: b"foreign"})
                else:
                    self.assertFalse(stage.exists())
                self.assertEqual(source.read_bytes(), b"source")

    @unittest.skipUnless(os.name == "posix", "requires POSIX directory and link semantics")
    def test_output_directory_alias_must_remain_stable(self):
        encoded = {"one.svg": b"new one", "two.svg": b"new two"}
        for change in ("none", "retarget", "remove"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                source = root / "graph.json"
                source.write_bytes(b"source")
                out, other, alias = root / "out", root / "other", root / "alias"
                out.mkdir()
                other.mkdir()
                alias.symlink_to(out, target_is_directory=True)
                old = {name: b"old " + name.encode() for name in encoded}
                for name, data in old.items():
                    (out / name).write_bytes(data)
                    (other / name).write_bytes(b"other")
                def mutate(path, stream, data):
                    count = stream.write(data)
                    if path.name == "two.svg" and change != "none":
                        alias.unlink()
                        if change == "retarget":
                            alias.symlink_to(other, target_is_directory=True)
                    return count
                with mock.patch("render_figures._write_stage_data", mutate):
                    if change == "none":
                        publish_figures(alias, encoded, source)
                    else:
                        with self.assertRaisesRegex(OSError, "output directory changed"):
                            publish_figures(alias, encoded, source)
                self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()},
                                 encoded if change == "none" else old)
                self.assertEqual({p.name: p.read_bytes() for p in other.iterdir()},
                                 {name: b"other" for name in encoded})

    def test_destination_changes_between_replacements_are_reported(self):
        encoded = {"one.svg": b"new one", "two.svg": b"new two", "three.svg": b"new three"}
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            source = root / "graph.json"
            source.write_bytes(b"source")
            out = root / "out"
            out.mkdir()
            for name in encoded:
                (out / name).write_bytes(b"old")
            replace = os.replace
            def change_after_first(stage, path):
                replace(stage, path)
                if path.name == "one.svg":
                    (out / "two.svg").write_bytes(b"changed")
            with mock.patch("render_figures.os.replace", change_after_first):
                with self.assertRaisesRegex(OSError, "already published: one.svg.*changed before replacement"):
                    publish_figures(out, encoded, source)
            self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()},
                             {"one.svg": b"new one", "two.svg": b"changed", "three.svg": b"old"})

    def test_checked_snapshot_reads_partial_chunks_and_clean_eof(self):
        graph = {"nodes": [], "edges": [], "label": "inert " + "é" * 40000}
        raw = json.dumps(graph, ensure_ascii=False).encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            source = pathlib.Path(tmp) / "graph.json"
            source.write_bytes(raw)
            real_read = os.read
            reads = []
            def partial(fd, size):
                data = real_read(fd, min(size, 997))
                reads.append((fd, size, len(data)))
                return data
            with mock.patch("render_figures.os.read", partial):
                actual, observed = load_snapshot(source)
            self.assertEqual(actual, graph)
            self.assertEqual(observed.st_size, len(raw))
            self.assertGreater(len(reads), 2)
            self.assertEqual(sum(r[2] for r in reads), len(raw))
            self.assertEqual(reads[-1][1:], (1, 0))
            with self.assertRaises(OSError):
                os.fstat(reads[-1][0])
            self.assertEqual(source.read_bytes(), raw)

    def test_cli_rejects_nonregular_snapshots_without_opening_them(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            valid = root / "valid.json"
            valid.write_text('{"nodes":[],"edges":[]}', encoding="utf-8")
            out = root / "figures"
            args = [sys.executable, str(HERE / "render_figures.py"),
                    "--graph", str(valid), "--out", str(out)]
            subprocess.run(args, check=True, capture_output=True)
            before = {p.name: p.read_bytes() for p in out.iterdir()}
            directory = root / "directory"
            directory.mkdir()
            paths = [directory]
            if os.name == "posix":
                link, dangling, fifo = (root / name for name in ("link", "dangling", "fifo"))
                link.symlink_to(valid)
                dangling.symlink_to(root / "absent")
                os.mkfifo(fifo)
                paths.extend((link, dangling, fifo))
            for path in paths:
                with self.subTest(path=path.name):
                    args[3] = str(path)
                    result = subprocess.run(args, capture_output=True, timeout=5)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn(b"invalid snapshot", result.stderr)
                    self.assertIn(b"not a regular input snapshot", result.stderr)
                    self.assertNotIn(b"Traceback", result.stderr)
                    self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, before)
                    args[-1] = str(root / "new")
                    self.assertEqual(subprocess.run(args, capture_output=True, timeout=5).returncode, 2)
                    self.assertFalse((root / "new").exists())
                    args[-1] = str(out)

    def test_snapshot_identity_changes_and_short_reads_are_rejected(self):
        raw = b'{"nodes":[],"edges":[]}'
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            source, replacement = root / "graph.json", root / "replacement"
            source.write_bytes(raw)
            replacement.write_bytes(raw)
            real_open = os.open
            opened = []
            def replace_before_open(path, flags):
                os.replace(replacement, source)
                fd = real_open(path, flags)
                opened.append(fd)
                return fd
            with mock.patch("render_figures.os.open", replace_before_open):
                with self.assertRaisesRegex(OSError, "changed before read"):
                    read_snapshot(source)
            with self.assertRaises(OSError):
                os.fstat(opened[0])
            if os.name == "posix" and hasattr(os, "O_NONBLOCK"):
                source.write_bytes(raw)
                opened.clear()
                def fifo_before_open(path, flags):
                    self.assertTrue(flags & os.O_NONBLOCK)
                    source.unlink()
                    os.mkfifo(source)
                    fd = real_open(path, flags)
                    opened.append(fd)
                    return fd
                with mock.patch("render_figures.os.open", fifo_before_open):
                    with self.assertRaisesRegex(OSError, "changed before read"):
                        read_snapshot(source)
                with self.assertRaises(OSError):
                    os.fstat(opened[0])
                source.unlink()
            real_read = os.read
            for change in ("short", "append", "unlink", "replace"):
                with self.subTest(change=change):
                    source.write_bytes(raw)
                    replacement.write_bytes(raw)
                    seen = []
                    def change_after_first_read(fd, size):
                        if not seen:
                            seen.append(fd)
                            data = real_read(fd, min(size, 5))
                            if change == "append":
                                with source.open("ab") as stream:
                                    stream.write(b" ")
                            elif change == "unlink":
                                source.unlink()
                            elif change == "replace":
                                os.replace(replacement, source)
                            return data
                        if change == "short":
                            return b""
                        return real_read(fd, size)
                    # Windows may prohibit unlinking/renaming an open handle.
                    if os.name != "posix" and change in ("unlink", "replace"):
                        continue
                    with mock.patch("render_figures.os.read", change_after_first_read):
                        with self.assertRaisesRegex(OSError, "input snapshot changed"):
                            read_snapshot(source)
                    with self.assertRaises(OSError):
                        os.fstat(seen[0])
            source.write_bytes(raw)
            self.assertEqual(read_snapshot(source)[0], raw)

    def test_source_change_after_capture_or_staging_preserves_reports(self):
        encoded = {name: b"new " + name.encode()
                   for name in ("one.svg", "two.svg", "three.svg", "four.svg")}
        graph = b'{"nodes":[],"edges":[]}'
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            source = root / "graph.json"
            out = root / "out"
            out.mkdir()
            for name in encoded:
                (out / name).write_bytes(b"old " + name.encode())
            before = {p.name: p.read_bytes() for p in out.iterdir()}
            source.write_bytes(graph)
            _, observed = load_snapshot(source)
            replacement = root / "replacement"
            replacement.write_bytes(graph)
            os.replace(replacement, source)
            with self.assertRaisesRegex(OSError, "input snapshot changed"):
                publish_figures(root / "new", encoded, source, source_stat=observed)
            self.assertFalse((root / "new").exists())
            _, observed = load_snapshot(source)
            write = pathlib.Path.write_bytes
            def change_during_stage(path, stream, data):
                count = stream.write(data)
                if path.name == "four.svg":
                    write(source, graph + b" ")
                return count
            with mock.patch("render_figures._write_stage_data", change_during_stage):
                with self.assertRaisesRegex(OSError, "input snapshot changed"):
                    publish_figures(out, encoded, source, source_stat=observed)
            self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, before)
            self.assertEqual(source.read_bytes(), graph + b" ")
            _, observed = load_snapshot(source)
            publish_figures(out, encoded, source, source_stat=observed)
            self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, encoded)

    def test_svg_title_attribute_and_text_are_escaped(self):
        title = 'A "quote" & <tag>'
        root = ET.fromstring(svg_doc(100, 100, title, []))
        self.assertEqual(root.attrib["aria-label"], title)
        self.assertEqual(root.find(NS + "title").text, title)


if __name__ == "__main__":
    unittest.main()
