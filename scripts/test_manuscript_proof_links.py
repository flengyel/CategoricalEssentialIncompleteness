"""Exercise the edition and line references used in Appendix E."""

import json
from pathlib import Path
import tempfile
import unittest

from check_manuscript import appendix_proof_links


class AppendixProofLinksTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.latex = self.root / "manuscript/latex"
        self.appendix = self.latex / "appendices/e-reading-lean-proofs.tex"
        self.appendix.parent.mkdir(parents=True)
        source = self.root / "Lean/CEIPalomar/Solution.lean"
        source.parent.mkdir(parents=True)
        source.write_text("namespace CEIPalomar\nend CEIPalomar\n")
        self.target = {
            "version": 204,
            "repository": "flengyel/CategoricalEssentialIncompleteness",
            "pdf": "manuscript/logical_consequence_and_essential_incompleteness_v204.pdf",
            "source_archive": "manuscript/logical_consequence_v204_source.zip",
        }
        self.repository = "https://github.com/" + self.target["repository"] + "/blob/"
        self.edition = self.repository + "cei-manuscript-v204/"
        self.template = (r"\newcommand{\CEIproof}[3]{\href{" + self.edition
                         + r"Lean/#1.lean\##2}{#3}}")
        self.citation = r"\CEIproof{CEIPalomar/Solution}{L1-L2}{The proof}"

    def links(self, extra="", citation=None):
        lines = [self.template, self.citation if citation is None else citation, extra]
        self.appendix.write_text("\n".join(lines))
        return appendix_proof_links(self.root, self.latex, self.target)

    def test_selected_source(self):
        self.assertEqual(self.links(), [self.edition + "Lean/CEIPalomar/Solution.lean#L1-L2"])

    def test_registered_commit(self):
        commit = "a" * 40
        self.target.update(version=205, registered_proof_record="entry.json")
        source = {"repository": self.target["repository"], "commit": commit}
        (self.root / "entry.json").write_text(json.dumps({"status": "registered", "source": source}))
        with self.assertRaisesRegex(RuntimeError, "outside the selected edition"):
            self.links()
        self.template = self.template.replace("cei-manuscript-v204", commit)
        self.assertEqual(self.links(), [self.repository + commit + "/Lean/CEIPalomar/Solution.lean#L1-L2"])
        with self.assertRaisesRegex(RuntimeError, "manuscript at its registered proof source"):
            self.links(r"\url{" + self.repository + commit + "/" + self.target["pdf"] + "}")
        self.template = self.template.replace(commit, "b" * 40)
        with self.assertRaisesRegex(RuntimeError, "outside the selected edition"):
            self.links()

    def test_raw_source_on_edition_branch(self):
        path = "Lean/CEIPalomar/Solution.lean?plain=1#L2"
        raw = "https://raw.githubusercontent.com/" + self.target["repository"]
        links = self.links(r"\url{" + raw + "/refs/heads/cei-manuscript-v204/" + path + "}")
        self.assertIn(self.edition + path, links)

    def test_mixed_editions(self):
        old_sources = [
            self.repository + "cei-v72-palomar-v3/Lean/CEIPalomar/Solution.lean",
            self.repository + "cei-v94-palomar-v4/Lean/CEIPalomar/Solution.lean",
            self.edition + "manuscript/logical_consequence_and_essential_incompleteness_v203.pdf",
            self.edition + "manuscript/logical_consequence_v203_source.zip?raw=1",
            "https://raw.githubusercontent.com/" + self.target["repository"]
            + "/cei-manuscript-v109/Lean/CategoricalEssentialIncompleteness/V46Comparison.lean",
            "https://palomar-registry.org/entry?id=PALOMAR-2026-11-22-000009&version=3",
        ]
        for url in old_sources:
            with self.subTest(url=url), self.assertRaises(RuntimeError):
                self.links(r"\href{" + url + "}{CEI}")

    def test_missing_proof_lines(self):
        with self.assertRaisesRegex(RuntimeError, "line range"):
            self.links(citation=self.citation.replace("L1-L2", "L1-L3"))


if __name__ == "__main__":
    unittest.main()
