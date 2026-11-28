# Lean verification of manuscript v107

The full Lean replay passed on `569f67d655e9c7024a0b6637ca707d43ac745bd4`, and the official full Comparator preflight accepted the three configured theorems and their auxiliary definition. Both independent whole-paper readings found one Lean omission in §2.1, p. 11. They found zero mathematical errors, zero ambiguities and zero gaps in the manuscript proofs. [Tested source](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/569f67d655e9c7024a0b6637ca707d43ac745bd4) · [Correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/FORMALIZATION_STATUS_V107.md) · [First reading](reviews/V107_WSL2_AUDITS/reader-one/REPORT.md) · [Second reading](reviews/V107_WSL2_AUDITS/reader-two/REPORT.md)

## The missing generality in §2.1

In a split restriction category, §2.1 identifies the restriction idempotents on an object $X$ with the subobjects of $X$ represented by restriction monomorphisms. These are all the subobjects of $X$ precisely when each monomorphism into $X$ in the total category has a partial inverse. At the tested commit, `RestrictionSubobjects.orderIso` identifies all subobjects with restriction idempotents under `MonoInverses C`, a hypothesis about every total monomorphism at every object. [Printed argument](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/manuscript/latex/sections/02-categorical-preliminaries.tex#L79-L90) · [Hypothesis and Lean theorem](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/Lean/CategoricalEssentialIncompleteness/V46RestrictionSubobjects.lean#L32-L127)

For example, equip the category consisting of one nonidentity morphism $0\to1$ with its total restriction structure. Every restriction idempotent is an identity and splits. The morphism $0\to1$ is monic and has no partial inverse because there is no morphism $1\to0$. The printed assertion applies to this category. The global premise of the existing Lean theorem fails there. The two readers independently proved the isomorphism onto the represented subobjects, including the criterion at a fixed target. These proof files were written during the readings and compiled against the tested imports. Comparator accepted all three configured statements at the frozen commit. [First supplemental proof](reviews/V107_WSL2_AUDITS/reader-one/Section2Order.lean.txt) · [Second supplemental proof](reviews/V107_WSL2_AUDITS/reader-two/RepresentedSubobjects.lean.txt) · [Configured declarations](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/Lean/comparator.json)

## Replay and axiom audit

The edition branch `cei-manuscript-v107` and the permanent candidate tag `cei-v107-palomar-v4` resolved to the tested SHA. At verification, the latest public Palomar record was v3 for manuscript v72. [Public version 3](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000009&version=3)

The controlling handoff was read at `32b97bfecab354e9fcc022fa4cabb8fffc6fbdfd`. That later commit changed two instruction files. A clean detached checkout of the edition selected manuscript 107 before verification. The serial wrapper recorded start commit `569f67d655e9c7024a0b6637ca707d43ac745bd4`, an empty starting diff and exit status 0. It ran from 2026-11-28T06:01:19Z to 2026-11-28T11:49:31Z (5 h 48 min 12 s) with `leanprover/lean4:v4.35.0-rc2` and `LEAN_NUM_THREADS=1`. [Controlling handoff](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/32b97bfecab354e9fcc022fa4cabb8fffc6fbdfd/docs/CODEX_MANUSCRIPT_V107_HANDOFF.md) · [Kernel receipt](V107_WSL2_LEAN_VERIFICATION.json.gz) · [Full wrapper output](V107_WSL2_LEAN_VERIFICATION.log.gz)

An earlier run on the same SHA stopped after 222 successful commands. Its outer process exited with status 143. The receipt records that interruption separately. The complete run repeated the checks from the beginning in its own detached checkout, under a transient WSL user service.

| Command | Exit status |
| --- | ---: |
| `cd Lean && lake exe cache get` | 0 |
| `python3 scripts/test_verify_axiom_parser.py` | 0 |
| `python3 scripts/verify.py --manuscript-only` | 0 |
| `cd Lean && lake build +CEIPalomar.Challenge +CEIPalomar.Solution +CEIPalomar.ManuscriptChecks` | 0 |
| `cd Lean && lake env lean -DwarningAsError=true ../scripts/check_cei_challenge.lean` | 0 |
| `cd Lean && lake env lean -DwarningAsError=true CEIPalomar/ManuscriptChecks.lean` | 0 |
| `bash scripts/verify-wsl.sh` | 0 |

All 2,101 replay commands completed successfully, including 2,093 strict module elaborations. All 16 dependency worktrees matched their manifest revisions before and after verification. The receipt preserves the raw command outputs, argument vectors and their hashes, 2,745 measured files, 11 additional inputs, and the two versions of the handoff. The inventories covered 35,112 current declarations in 1,174 modules and 1,274 retained declarations, with 0 names in common.

| Transitive axiom | Current declarations | Retained declarations |
| --- | ---: | ---: |
| `Classical.choice` | 27,125 | 1,221 |
| `Quot.sound` | 27,582 | 1,232 |
| `propext` | 29,320 | 1,251 |

The separate Rice–Shapiro regression also passed. Each of its three declarations uses only `propext`. The CEI Comparator configuration permits `propext`, `Quot.sound` and `Classical.choice`. [Rice–Shapiro regression](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/Lean/Tests/AxiomRegression.lean) · [CEI manuscript checks](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/Lean/CEIPalomar/ManuscriptChecks.lean)

## Manuscript artifacts and Comparator

The published PDF, source archive and metadata matched the candidate’s Git objects. The PDF has 107 pages and SHA-256 `6fe6733a9266563a5a18c36ce06b127cfc11200f5f3934426b27221ac63794fc`. The source archive has SHA-256 `c123e33c03b1a104168bf050f218ec06f2652541ffb9b463fa661ff05e0d65ac`. Its Appendix E matches the checkout. All seven Appendix E subsections, both published-v3 registry citations and all 21 Lean links were checked in the PDF. Theorem 4.7 spans pp. 22–23, including its initiality clause on p. 22. Corollary 4.8 starts on p. 23 and its Boolean construction is on p. 24. Lemma 8.9 starts on p. 63. [Candidate PDF](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/cei-manuscript-v107/manuscript/logical_consequence_and_essential_incompleteness_v107.pdf) · [Edition manifest](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/MANUSCRIPT_CURRENT.json)

The parsed two-paragraph `project.description` matches the approved text without its terminal newline, with SHA-256 `93bfd976d844fefaece566254ab9db6e30b230e98836a947397d74f3b21f8dd6`. The pinned renderer’s extraction of the opening module comment yields `e12cd7d9831f1e91a6ead9803514ccda083a4ed936c4db3be42090818b86339e`. These are comparisons of the source bytes. [Approved abstract](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/docs/PALOMAR_ABSTRACT.txt) · [Statement file](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/Lean/CEIPalomar/Challenge.lean)

GitHub Actions ran the full `palomar-standard-v1` preflight at this edition SHA, using `Lean`, `Lean/comparator.json` and `Lean/formalization.yaml`. Its mechanical report records `pass`, matches metadata SHA-256 `5081736e45c3cf298e7f29357fed5dad01c2ec5642b037a5ee74f86642fcc9b3`, and records the accepted Lean and NanoDa checks. It screened 2,732 Lean sources. The pipeline pin was `046554302064b2c83c2b924bea6db87fc5900c68`. [Official run](https://github.com/flengyel/CategoricalEssentialIncompleteness/actions/runs/46112293111) · [Official artifact](https://github.com/flengyel/CategoricalEssentialIncompleteness/actions/runs/46112293111/artifacts/15251220521) · [Archived mechanical report](palomar/v107-preflight/mechanical-report.json)

| File | SHA-256 |
| --- | --- |
| Compressed kernel receipt | `8c50812aff4362764f162c75092525763758d905d902b09f4c89faca948368e8` |
| Native verification JSON | `f9625f6525b11c19317d8b6408aeb633b71a161d0f2ff8b8924158aed05a3f73` |
| Full uncompressed wrapper output | `78362df9d304c544e4db6687265554594f036d45697314525a3c4d1671c9cf19` |
| Official mechanical report | `b8cf67fce42bee46e3092c9d37b039fbf7b5f3cbbe5eb2233b2ff2e17321048c` |
