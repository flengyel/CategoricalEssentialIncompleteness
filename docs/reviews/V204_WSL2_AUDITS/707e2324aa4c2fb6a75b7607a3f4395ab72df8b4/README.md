# Independent whole-paper audits of CEI v204

Both readers reconstructed the manuscript before consulting Lean or the correspondence. Each compared the printed hypotheses, quantifiers, witnesses and conclusions with the proofs and then checked the native kernel receipt for `707e2324aa4c2fb6a75b7607a3f4395ab72df8b4`. The second reader completed the comparison independently of the first report. Both reports cover the abstract, Preface, §§1–10 and Appendices A–E. [Tested manuscript](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/manuscript/logical_consequence_and_essential_incompleteness_v204.pdf) · [Correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/FORMALIZATION_STATUS_V204.md) · [Kernel receipt](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/dd8d871238b33dc6300aca95f1597bfc8802d6fa/docs/reviews/V204_WSL2_REPLAY/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/README.md)

| Report | Mathematical errors | Ambiguities | Lean omissions | Proof gaps | Unchecked passages |
| --- | ---: | ---: | ---: | ---: | ---: |
| [First independent report](reader-1.md) | 0 | 0 | 0 | 0 | 0 |
| [Second independent report](reader-2.md) | 0 | 0 | 0 | 0 | 0 |

The consecutive clean count is **2/2**. The readers accounted for all 79 numbered results, three numbered definitions and the unnumbered assertions and inferences. The correspondence records 3,498 mathematical clauses, 55 additional proof inferences and 148 citations to 57 works. The PDF ref and the edition ref in all 34 Appendix E proof citations resolve to the exact tested SHA. The 38 link annotations in the PDF cover the 34 verified proof ranges. [Public edition refs and proof ranges](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/dd8d871238b33dc6300aca95f1597bfc8802d6fa/docs/reviews/V204_PALOMAR_PREFLIGHT/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/published-edition.json) · [Assertion ledger](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/docs/reviews/V204_WSL2_DEVELOPMENT/ASSERTION_CORRESPONDENCE.json.gz) · [Binding to the receipt](blind-readings/binding.json)

At the time of these audits the two GitHub branches served the v204 release candidate. The latest public Palomar registration was v3, for manuscript v72 at `efda31344ec6420142468ab28af9d96deab571e7`. [Public version history](https://data.palomar-registry.org/versions/PALOMAR-2026-11-22-000009.json)

| Evidence | First reader | Second reader |
| --- | --- | --- |
| Manuscript-first reconstruction | [First reading](blind-readings/reader-1.zip) | [Second reading](blind-readings/reader-2.zip) |
| Mathematical and Lean source comparison | [First comparison](source-comparisons/reader-1-source.zip) | [Second comparison](source-comparisons/reader-2-source.zip) |
| Sealed final report and supporting records | [First packet](reader-1-final.zip) | [Second packet](reader-2-final.zip) |
| Final report SHA-256 | `3b17e8c866d55807ffa9345ff73ae5ef37a1a9a954211e192bdfb9302e46fda5` | `f5aecc8dba182ccb94f6c143f08655420cf05e3d21640a572254ef319801d195` |

The SHA-256 of the uncompressed native receipt is `1a3b0f25bf97a06dc06a580c66133607b1e59fd420c2897c05eb259accfd58bd`. The archive includes checksums for the reconstructions, source comparisons and counted reports. [Counted report digests and findings](counted-reports.json) · [Audit file digests](SHA256SUMS)
