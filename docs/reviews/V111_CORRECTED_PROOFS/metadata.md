# Abstract and edition metadata for manuscript v111

The candidate metadata reproduces the full 205-word manuscript abstract in both Palomar fields. At manuscript commit `727a6d50e2e7f40691514bf6d8a7163f0bbc2410`, each field appended the same 39-word description of the selected proofs. Both copies of that paragraph were removed. The three selected declarations and their scope remain in `status.scope`, `alignment.statements`, `Lean/comparator.json`, and the opening comment of `Lean/CEIPalomar/Challenge.lean`. The two changed YAML values are `project.description` and `sources[0].id`. This final comparison uses the corrected manuscript PDF and ZIP identified below. It supersedes the earlier link inventory for the PDF at `727a6d5`. The original report and evidence are preserved in `metadata-baseline-727a6d5/`.

## Whole-field comparison

The reference text is the single abstract in `manuscript/latex/abstract.tex`, included first after the title in `main.tex`. The comparison removed the TeX environment and its one italic title wrapper, removed the Markdown emphasis around that title, folded whitespace, and mapped the printed right apostrophe in “Montagna’s” to the ASCII apostrophe used in the source. The PDF was read from the printed heading “Abstract” to the page 1 footer using `pdftotext -f 1 -l 1 -layout`. PyYAML parsed the actual folded string value of `project.description`. Complete fields were compared, including their ending after “a three-point space.” The resulting UTF-8 SHA-256, without a trailing newline, is `713b86b3b5157094c441a700f9d49d04018a5269f2371408b743fc8f7bc310c8` (1,456 characters, 205 whitespace-delimited words).

| Copy | Evidence |
|---|---|
| Active TeX and archived TeX | The ZIP member `latex/abstract.tex` is byte-identical to the active TeX, SHA-256 `0f384114812f468826b1bd1c181924a08b73bd7b57dc43f5aba4db41f8c3d91e`. |
| Edition PDF and `manuscript/latex/main.pdf` | Page 1 yields the reference text. The two complete PDFs are byte-identical. |
| Root README | The entire “Abstract” section yields the reference text. |
| Local arXiv entry | The entire `manuscript/arxiv/abstract.txt` is the reference text, including original spelling and punctuation. Its Git blob is `c67adae545e8134e1ff00d5a876b44bc5a5b3688`. The separately preserved `abs_one14` comparison is an earlier approved text. No change to the arXiv field was needed. |
| Palomar display text and YAML | The parsed `project.description` equals the arXiv file character for character and equals `docs/PALOMAR_ABSTRACT.txt` after dropping that file’s final newline. This stronger comparison requires no typographic normalization. |

The pinned v0.4 schema describes the field as an account of the mathematical content and principal results of the formalization and accepts a string. It does not specify a second paragraph. Historical v102–v109 handoffs recorded a second paragraph as an editorial choice. The current repository checks do not require it. [Pinned schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json)

## Edition and source locators

| Item | Observation |
|---|---|
| Title and author | The title page, PDF properties, project and source entries in the YAML, and repository README identify *Logical consequence and essential incompleteness in recursion categories*, Florian Lengyel. The PDF title property appends “– Version 111”; the printed date is 29 November 2026. The PDF creation and modification timestamps are both `2026-11-29T00:00:00Z`. The PDF Subject and Keywords fields are empty and it has no XMP stream. |
| Edition | The title page, README files, YAML source locator, current handoff, and manifest agree on v111 and the date. The manifest selects the PDF, ZIP, 26 TeX files, and the correspondence. Its 29 byte-count, SHA-256 and Git-blob triples matched. All 27 source ZIP members matched the checkout byte for byte, including the source README. The current manuscript-only receipt agrees with all measured digests. |
| PDF and source | The 109-page PDF has SHA-256 `5264d38fa718f6c66a349348a0030eacbfa21b4ef5ca6435e633a2262fd34e88`. The source ZIP has SHA-256 `8511099f5275f6ff61652ec19e92b944701cb86a0f12ee83c1e25cd792edccec`. The v111 handoff gives both. |
| Source location in the YAML | The corrected PDF URL names the fixed edition branch `cei-manuscript-v111-review-20261129` and the manifest-selected PDF. Publication of the branch at the final candidate SHA and verification of the remote PDF are separate steps. An eventual permanent preflight tag also has its own purpose. |
| Printed locators and scope | The statement of Theorem 4.7 begins on p. 23 and gives the initiality clause on p. 24. Corollary 4.8 and the proof constructing a closed, consistent, complete extension from a Boolean assignment are on p. 25. Lemma 8.9 on p. 63 assumes PA is consistent and constructs the arithmetic example. The selected third declaration is its existential consequence. All three listed YAML declaration names agree in order with the comparator configuration. |
| Correspondence | Recursive traversal of `main.tex` counted 18 theorem, 29 proposition, 19 lemma, 13 corollary and three definition environments. The 82 distinct numbered rows in the v111 correspondence reproduce those counts and occur in the rendered paper. Both current READMEs and the YAML review count agree. The reusable release procedure now directs readers to the candidate’s manifest-selected correspondence and specifies 79 results and three definitions for v111. The historical v66 guide and v72 registration retain their 77-result count. |
| Other fields | The YAML classifies the project as math.LO, math.CT and MSC 03F40, 03D75, 03G30, lists Florian Lengyel as the responsible maintainer, and identifies Apache-2.0 as the software license. The manuscript terms are documented separately in `manuscript/NOTICE.md`. No edition-specific claim is attached to the YAML schema version v0.4 or the Lake package version 0.1.0. A full tracked tree search found no independent CITATION.cff, Zenodo, CodeMeta, or arXiv submission metadata file beyond the arXiv abstract. The GitHub Releases endpoint returned an empty list. |

## Appendix E and its cited source revisions

The “Reading the Lean proofs” bookmark opens p. 103. Appendix E and “References” share p. 107. The audit expanded the URL macros in the appendix’s LaTeX, compared those targets with the PDF annotations across the bookmark span, resolved the three named refs to commits, and retrieved every source at its exact commit. All 28 distinct GitHub links point to existing line spans. There are 26 Lean spans and two references to the correspondence. The registry entry is a separate URL, cited on pp. 104 and 105.

| Ref as printed | Resolved commit | Linked targets |
|---|---|---|
| `cei-v72-palomar-v3` | `efda31344ec6420142468ab28af9d96deab571e7` | Two spans in the registered `Solution.lean`. Lines 83–110 on p. 104 give the criterion and Boolean extension, and lines 114–145 on p. 105 give the existential consequence. |
| `cei-v94-palomar-v4` | `62fdf74cf37c8ef8126b2a6ea97acc10d76b3f0f` | Nineteen Lean spans. The annotated tag was peeled to its commit. |
| `cei-manuscript-v109` | `55f5e1ce2c6bd12fd8352112f42d2273f3c674ef` | One Lean span for the range calculation in §E.4. |
| `727a6d50e2e7f40691514bf6d8a7163f0bbc2410` | The printed full SHA | Four Lean spans for the presentation data, soundness hypothesis, separator lift and slice implication. The two source notes refer to the correspondence at lines 13–21 on p. 104 and line 11 on p. 105. |

The archived comparison at `727a6d5` measured 22 Lean spans in that PDF. The final appendix adds the six targets in the last row. The current audit records each URL, page, resolved ref, source file hash, and first and last line of the cited span in `metadata-links.json`.

The named v3 record remains the v72 manuscript, source `efda31344ec6420142468ab28af9d96deab571e7`. Its abstract and page numbers describe v72. Earlier numbered editions and the historical import data in `MANUSCRIPT_SOURCE.json` likewise retain their original identities. The repository’s v103/v107 preflight reports and the existing v3 publication provide no current v111 preflight, publication, or version assignment.

## Public repository summary

The GitHub About field, retrieved separately from the public repository API, read “Lean formalization of  Logical consequence and incompleteness in recursion categories”. It omits “essential” from the title and contains a doubled space. This is an administrative short description outside the candidate source tree. The entry and its disposition should be recorded separately from the seven verified abstract representations. A fresh public API read during the final check returned the same blurb. [Repository API](https://api.github.com/repos/flengyel/CategoricalEssentialIncompleteness)

## Verification scope

This comparison checks content identity, bibliographic metadata, publication references and the printed locations. The project hold covers Lean proof development, formal audits, kernel replay, Comparator, and Palomar actions. No new formal or service verification is claimed. The final review should identify the public candidate SHA, its fixed edition branch, and the measured PDF bytes. An eventual submission will require the distinct replay, independent formal audits, official preflight and author decisions specified in the release procedure.
