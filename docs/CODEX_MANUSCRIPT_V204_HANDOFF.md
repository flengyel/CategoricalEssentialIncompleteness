# Manuscript v204

All 34 proof citations in Appendix E address the Lean sources on `cei-manuscript-v204`. The links in E.3 identify the positive and negative split domains of the equational diagonal and consistency of its signed theory. Those in E.6 identify the specialization morphism, its value on every standard index and independence at each consistent index. The Palomar metadata names the PDF on `cei-manuscript-v204-palomar`. Verify that this PDF ref and the Appendix E ref both resolve to the exact tested commit selected for registration. [Appendix E](../manuscript/latex/appendices/e-reading-lean-proofs.tex) · [Metadata](../Lean/formalization.yaml)

The manuscript-only check resolves the source file and line range of each proof citation. The regression tests include the v72 and v94 proof links, the v3 registration link and an older PDF served from the current branch. Run `python3 -m unittest discover -s scripts` at the repository root. [Proof-link tests](../scripts/test_manuscript_proof_links.py)

In §6 the zero numeral has code 23 and a successor numeral has head 21. Kleene gives these assignments on p. 256 and uses them in the equational alphabet on p. 276. The corrected recursion occurs in both the ordinary numerical syntax and the internal syntax of every model of PA. The regression checks state both equations at both types. [§6](../manuscript/latex/sections/05-syntactic-recursion-category.tex#L43) · [Kleene, §§52 and 56](https://www.scribd.com/document/991683555/Introduction-to-Metamathematics-by-Stephen-Cole-Stephen-Cole-Kleene-1950-D-Van-Nostrand-Company-Inc-35b81f8afbac86b8f89a6edeb8687039) · [Typed checks](../Lean/CategoricalEssentialIncompleteness/V46KleeneEquationalChecks.lean)

Proposition D.3 cites Kleene’s Theorem 30, p. 210 for Gödel’s second incompleteness theorem in first-order arithmetic. The proof uses the quotient into PA with a sentence asserting that PA proves a contradiction. [Proposition D.3](../manuscript/latex/appendices/d-faithful-family.tex#L155) · [Guarded equational diagonal](../Lean/CategoricalEssentialIncompleteness/V46EquationalStandardSeparability.lean)

| Artifact | SHA-256 |
| --- | --- |
| [121-page PDF](../manuscript/logical_consequence_and_essential_incompleteness_v204.pdf) | `39fdf483944eb0aebba0887101949440a5b50b4bd43848f4d0af3574a09c4f3b` |
| [LaTeX source archive](../manuscript/logical_consequence_v204_source.zip) | `47442c57f7b73e3985c967558830f71792fc80bd7dffa6bc40b480e84d1d3b37` |
| [Approved 205-word abstract](PALOMAR_ABSTRACT.txt) | `40087437648c7c0583fff10c4173ce837da2ccedd512486fdf65726c03b801cd` |
| [Preface](../manuscript/latex/preface.tex) | `58dcd698606b0e8de4145302038b30a9fe92d1e860767debb49aba3a540687b8` |

The material for the two independent readings comprises the 26 recursively included LaTeX files and the PDF. Its checksum list has SHA-256 `70f7c256f602e46405999517ddfac13efa8cc5ac3d63602853d2689d9db736aa`. Both the manuscript and the Lean proof citations are checked against the edition manifest. The approved abstract and preface have the same bytes as in v202 and v203. [Manifest](../MANUSCRIPT_CURRENT.json) · [Manuscript-only receipt](V204_MANUSCRIPT_VERIFICATION.json)

The v202 replay at `0774dbc805bf7f8fa62a9cff0d297b9cea68a8f2` passed all 2,644 native commands and six follow-up checks. Its decompressed receipt has SHA-256 `898888c77de5ba0e0a68b0f1ab320135f01f69bb475d3c94687f8e5a6dfaf4f7`. Both independent readings identified correspondence gaps at that SHA. [V202 receipt and reports](reviews/V202_WSL2_REPLAY/0774dbc805bf7f8fa62a9cff0d297b9cea68a8f2/)

The v204 correspondence indexes 79 numbered results, three numbered definitions and the unnumbered arguments throughout the paper. The v204 proof changes require a full guarded replay and two consecutive independent reports on the same tested revision. Requests for Palomar intake and public registration are separate decisions by the author. [Whole-paper correspondence](../FORMALIZATION_STATUS_V204.md) · [Assertion ledger](reviews/V204_WSL2_DEVELOPMENT/ASSERTION_CORRESPONDENCE.json.gz) · [WSL2 instructions](CODEX_WSL2_CURRENT.txt)
