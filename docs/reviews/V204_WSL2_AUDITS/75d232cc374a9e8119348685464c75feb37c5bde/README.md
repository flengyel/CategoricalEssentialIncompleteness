# Independent whole-paper audits of CEI v204

Both readers reconstructed the manuscript before consulting Lean or the correspondence. Each compared the printed hypotheses, quantifiers, witnesses and conclusions with the proofs and then checked the native kernel receipt for `75d232cc374a9e8119348685464c75feb37c5bde`. The second reader completed the comparison independently of the first report. Both reports cover the abstract, Preface, §§1–10 and Appendices A–E. [Tested manuscript](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/manuscript/logical_consequence_and_essential_incompleteness_v204.pdf) · [Correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/FORMALIZATION_STATUS_V204.md) · [Kernel receipt](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/70c66f1bbc4d66d3e59c1fba3546e0f0736e449d/docs/reviews/V204_WSL2_REPLAY/75d232cc374a9e8119348685464c75feb37c5bde/README.md)

| Report | Mathematical errors | Ambiguities | Lean omissions | Proof gaps | Unchecked passages |
| --- | ---: | ---: | ---: | ---: | ---: |
| [First independent report](reader-1.md) | 0 | 0 | 0 | 0 | 0 |
| [Second independent report](reader-2.md) | 0 | 0 | 0 | 0 | 0 |

The consecutive clean count is **2/2**. The readers accounted for all 79 numbered results, three numbered definitions and the unnumbered assertions and inferences. The correspondence records 3,498 mathematical clauses, 55 additional proof inferences and 148 citations to 57 works. Each of the 34 Appendix E proof citations resolves to the v204 edition branch. [Assertion ledger](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/docs/reviews/V204_WSL2_DEVELOPMENT/ASSERTION_CORRESPONDENCE.json.gz) · [Binding to the receipt](blind-readings/binding.json)

| Evidence | First reader | Second reader |
| --- | --- | --- |
| Manuscript-first reconstruction | [First reading](blind-readings/reader-1.zip) | [Second reading](blind-readings/reader-2.zip) |
| Mathematical and Lean source comparison | [First comparison](source-comparisons/reader-1-source.zip) | [Second comparison](source-comparisons/reader-2-source.zip) |
| Sealed final report and supporting records | [First packet](reader-1-final.zip) | [Second packet](reader-2-final.zip) |
| Final report SHA-256 | `d12bc55ecede6edc68a6387a4ee2945d5b06489c9b8d75ef127823022880f5cf` | `65317f8601dac0a7acb8995c538838604d78a69e7fe0edf241f7b8f2a1810110` |

The SHA-256 of the uncompressed native receipt is `0f0fa2dd8763c8619e1fd1f76c7e4c6df52453a1c7836234420a64cdd1e3ff25`. The archive includes checksums for the reconstructions, source comparisons and counted reports. [Audit file digests](SHA256SUMS)
