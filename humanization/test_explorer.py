"""Check the saved explorer against the adjacent TeX file using the standard library."""

import hashlib
import json
import re
import unittest
from graphlib import TopologicalSorter

from generate import (HERE, OUTPUT, SOURCE, SIGNED, PARTS, LABEL, KINDS, ALIGN,
                      EQUATION, align_rows, dependencies, extract)


class ExplorerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = SOURCE.read_text(encoding="utf-8")
        cls.raw, cls.sections = extract(cls.source)
        payload = OUTPUT.read_text(encoding="utf-8")
        cls.data = json.loads(payload.removeprefix("window.PROOF_DATA=").removesuffix(";\n"))
        cls.items = {item["id"]: item for item in cls.data["items"]}
        cls.direct = {(edge["from"], edge["to"]) for edge in cls.data["edges"]}

    def test_source(self):
        self.assertEqual(SOURCE.resolve().parent, HERE)
        self.assertEqual(self.data["source"], SOURCE.name)
        self.assertEqual(self.data["sha256"], hashlib.sha256(self.source.encode()).hexdigest(),
                         "The review copy has changed. Run generate.py to refresh data.js.")
        self.assertEqual(list(self.raw), list(self.items))
        self.assertEqual(len(self.items), len(self.data["items"]))
        for k, raw in self.raw.items():
            for field in ("number", "line", "proofLines", "title", "kind"):
                self.assertEqual(self.items[k].get(field), raw.get(field), (k, field))
            for field in PARTS:
                self.assertEqual(bool(self.items[k][field]), bool(raw[field]), (k, field))

    def test_proofs(self):
        lines = self.source.splitlines()
        proofs = [line for i in self.items.values() for line in i.get("proofLines", [])]
        self.assertCountEqual(proofs, [i for i, line in enumerate(lines, 1)
                                      if line.lstrip().startswith(r"\begin{proof}")])
        for item in self.items.values():
            if item["kind"].lower() in KINDS.split("|"):
                self.assertIn(r"\begin{" + item["kind"].lower() + "}", lines[item["line"]-1])
            for line in item.get("proofLines", []):
                key = "prop:uniform" if item["id"] == SIGNED else item["id"]
                if r"\ref{" in lines[line-1]:
                    self.assertIn(r"\ref{" + key + "}", lines[line-1])
        self.assertEqual(len(self.items["prop:avoid"]["proofLines"]), 2)
        # The anonymous Section 4 proof after the socle lemma is deferred.
        self.assertGreater(self.items["prop:stages"]["proofLine"], self.items["lem:pieces"]["proofLine"])
        self.assertGreater(self.items["th:bounds"]["proofLine"], self.items["prop:control"]["proofLine"])

    def test_links_and_equations(self):
        entries = "\n".join(i[part] for i in self.items.values() for part in PARTS)
        self.assertNotRegex(entries, r"EXPLORER(?:EQUATION|FIGURE)|explorer(?:ref|cite):|notation:")
        self.assertFalse(set(re.findall(r'data-ref="([^"]+)"', entries)) - set(self.items))
        equations = {m[1] for m in EQUATION.finditer(ALIGN.sub(align_rows, self.source))}
        destinations = re.findall(r'data-equation-target="([^"]+)"', entries)
        self.assertCountEqual(destinations, equations | {"fig:merge"})
        self.assertTrue(set(re.findall(r'data-equation="([^"]+)"', entries)) <= set(destinations))
        self.assertTrue((HERE / "merge.svg").is_file())
        self.assertIn('src="merge.svg"', entries)
        self.assertIn('href="' + SOURCE.name + '"', (HERE / "index.html").read_text(encoding="utf-8"))

    def test_definitions(self):
        labels = re.findall(r"\\begin\{definition\}\[[^\]]+\]\\label\{(def:[^}]+)\}", self.source)
        definitions = [i for i in self.items.values() if i["kind"] == "Definition"]
        self.assertEqual(len(labels), self.source.count(r"\begin{definition}"))
        self.assertEqual([i["id"] for i in definitions], labels)
        counters = {}
        for item in definitions:
            key = item["id"]
            section = item["number"].split(".")[0]
            counters[section] = counters.get(section, 0) + 1
            self.assertRegex(section, r"^D[0-9]+$")
            self.assertEqual(item["number"], f"{section}.{counters[section]}")
            self.assertTrue(item["statement"].strip(), key)
            self.assertTrue(any(a == key for a, b in self.direct), f"Unused definition {key}")
        for key, item in self.items.items():
            if item["kind"] in {"Theorem", "Lemma", "Proposition", "Corollary", "Example"}:
                self.assertTrue(any(a in labels and b == key for a, b in self.direct),
                                f"No definitions attached to {key}")
        for key, dep in (("th:separation", "def:separation"), ("def:separation", "def:automata"),
                         ("def:phase", "def:period"), ("def:row-root", "def:row")):
            self.assertIn(f'data-ref="{dep}"', self.items[key]["statement"])
            self.assertIn((dep, key), self.direct)

    def test_graph(self):
        owners = {label: key for key, item in self.raw.items() for part in PARTS
                  for label in re.findall(LABEL, item[part])}
        self.assertEqual(self.data["edges"], dependencies(self.raw, owners))
        graph = self.data["graph"]
        full = graph["full"]
        nodes = full["nodes"]
        self.assertEqual(set(nodes), set(self.items))
        self.assertEqual(set(graph["focus"]), set(self.items))
        parents = {k: set() for k in nodes}
        for a, b, path in full["paths"]:
            self.assertIn((a, b), self.direct)
            parents[b].add(a)
            self.assertTrue(path.startswith("M"))
        ancestors = {}
        for key in TopologicalSorter(parents).static_order():
            ancestors[key] = parents[key].union(*(ancestors[k] for k in parents[key]))
        for a, b in self.direct:
            self.assertIn(a, ancestors[b], (a, b))
            for endpoint in (a, b):
                view = graph["focus"][endpoint]
                self.assertIn((a, b), {(f, t) for f, t, _ in view["paths"]})
                for k, pos in view["nodes"].items():
                    self.assertEqual(pos, nodes[k])
        for k in ("cor:transfer", "prop:control", "prop:stages", "lem:threshold", "th:bounds"):
            self.assertIn(k, ancestors["th:separation"])
        self.assertIn(SIGNED, ancestors["raw:first"])
        self.assertIn("raw:recipe", ancestors["prop:uniform"])


if __name__ == "__main__":
    unittest.main()
