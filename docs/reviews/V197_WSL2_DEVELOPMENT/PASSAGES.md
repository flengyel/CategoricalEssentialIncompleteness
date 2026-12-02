# Source locations and correspondence for v197

The frozen edition is `65c9fe0b87aff149539bd8ea8c0aa83b5b8d2a6d`. Its LaTeX tree is `f843ead0d0f6920a1d938cf5a40209373bd0c323`. The index follows each input in place, including the return to Section 8 after the four included files. Each passage has its source path, inclusive line numbers, text and SHA-256 digest. Reconstructing the source from these spans accounts for every nonblank line exactly once. [Passage index](PASSAGE_INDEX.json.gz) · [Active correspondence](../../../FORMALIZATION_STATUS_V197.md)

| Coverage | Count |
| --- | ---: |
| LaTeX files | 26 |
| Numbered results with statement and proof locations | 79 |
| Numbered definitions with statement locations | 3 |
| Source blocks including structural material and bibliography | 792 |
| Citation occurrences, counting each work in a multiple citation | 140 |
| Distinct cited works | 54 |

Open the gzip file as UTF-8 JSON. The `numbered` dictionary links each TeX label to the statement and proof passages, and to the working correspondence for its quantified parameters, hypotheses and Lean declarations. The `passages` array contains the unnumbered paragraphs, individual proof paragraphs, examples, remarks and front matter. Its one-based IDs identify a passage across the citation and proof tables. Within a passage, zero-based string end offsets locate sentence or display segments. Segment counts depend on mathematical punctuation. The `citation_locations` dictionary gives all 140 occurrences with the printed locator.

A total of 247 blocks agree with paragraphs in the reader's source at v111 commit `193398d3908fc7a1831af3d599a48f1a9e42d827` after whitespace normalization. The corresponding historical locators retain the original reader's declaration names. Current verification requires a tested commit for the actual Lean sources. The remaining blocks include material introduced since the earlier reading and changes in paragraph boundaries. The independent full reports must examine the mathematical assertions within every block.

The focused passage records cover partial-map slices, signed finite support, proof-code representations, evaluator indices and change of parameter. Each specifies which conclusions have been checked and any additional hypothesis a proof still uses. [Span and appendix calculations](SPANS_AND_APPENDICES.md) · [List and rule algebras](APPENDIX_A_LISTS.md) · [Support](SIGNED_SUPPORT.md) · [Coding](ARITHMETIC_CODES.md) · [Numberings](EVALUATOR_NUMBERINGS.md) · [Independence](ARITHMETIC_INDEPENDENCE.md) · [Parameter stability](PARAMETER_STABILITY.md)


The citation table has one row per occurrence. It gives the text used for each work, the extent of primary-source access, its hypotheses and conclusion, its role in this passage, and the Lean application when one has been identified. Earlier records for 47 works identify 45 local primary copies or extracts by SHA-256. For three comparisons in §1, the current record identifies the precise original pages still needed. The accompanying application table locates 22 specific uses of external results or recognizable mathematical inputs in the current Lean files. Each row includes the checked expression, its direct imports and the current source digest. [Citation uses](SOURCE_USES.tsv) · [External theorem applications](EXTERNAL_LEAN_APPLICATIONS.tsv)
