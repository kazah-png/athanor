"""Reporting regressions; synthetic snapshots, no research run required."""
from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET

from render_figures import (
    figure_counterexample, figure_dag, figure_outcomes, figure_pipeline,
    svg_doc,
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

    def test_svg_title_attribute_and_text_are_escaped(self):
        title = 'A "quote" & <tag>'
        root = ET.fromstring(svg_doc(100, 100, title, []))
        self.assertEqual(root.attrib["aria-label"], title)
        self.assertEqual(root.find(NS + "title").text, title)


if __name__ == "__main__":
    unittest.main()
