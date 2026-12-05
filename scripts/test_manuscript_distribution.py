"""Check the separate PDF and TeX inventory of a manuscript distribution."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from check_manuscript import check_manuscript, git_blob


class ManuscriptDistributionTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.tex = self.root / "manuscript/latex"
        self.tex.mkdir(parents=True)
        (self.tex / "main.tex").write_text(r"\input{preamble}" + "\n")
        (self.tex / "preamble.tex").write_text("Version 1\n")
        self.pdf = self.root / "manuscript/paper_v1.pdf"
        self.pdf.write_bytes(b"%PDF-1.4\n")
        (self.root / "status.md").write_text("# Correspondence for manuscript v1\n")
        (self.root / "Lean/Example").mkdir(parents=True)
        (self.root / "Lean/Example/Audit.lean").write_text("module\n")
        paths = [self.pdf, self.tex / "main.tex", self.tex / "preamble.tex"]
        self.manifest = dict(version=1, artifact_layout="pdf-and-tex", pdf="manuscript/paper_v1.pdf",
                             entry_point="manuscript/latex/main.tex", correspondence="status.md",
                             statement_audit="Example.Audit", axiom_audit="Example.Audit", production_prefix="Example.Audit",
                             audit_marker="Audit", files=[self.record(p) for p in paths])

    def record(self, path):
        data = path.read_bytes()
        return dict(path=path.relative_to(self.root).as_posix(), size=len(data),
                    sha256=hashlib.sha256(data).hexdigest(), git_blob=git_blob(data))

    def check(self):
        (self.root / "MANUSCRIPT_CURRENT.json").write_text(json.dumps(self.manifest))
        return check_manuscript(self.root)

    def test_current_pdf_and_recursive_inputs(self):
        report = self.check()
        self.assertEqual(report["artifact_layout"], "pdf-and-tex")
        self.assertEqual(report["tex_files"], 2)
        self.assertNotIn("source_archive_matches", report)

    def test_excluded_editions_and_archives(self):
        for name in ["older.pdf", "source.zip", "old.tex"]:
            with self.subTest(name=name):
                path = self.root / "manuscript" / name
                path.write_text("older manuscript")
                with self.assertRaisesRegex(RuntimeError, "Unlisted manuscript"):
                    self.check()
                self.manifest["files"].append(self.record(path))
                with self.assertRaises(RuntimeError):
                    self.check()
                self.manifest["files"].pop()
                path.unlink()

    def test_pdf_must_be_manifested(self):
        self.manifest["files"] = [r for r in self.manifest["files"] if r["path"] != self.manifest["pdf"]]
        with self.assertRaisesRegex(RuntimeError, "exactly the current PDF"):
            self.check()

    def test_existing_layout_still_requires_the_archive(self):
        del self.manifest["artifact_layout"]
        with self.assertRaisesRegex(RuntimeError, "source_archive"):
            self.check()


if __name__ == "__main__":
    unittest.main()
