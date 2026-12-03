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


The citation table records the source, hypotheses, conclusion and use of each citation. Earlier records for 47 works identify 45 local primary copies or extracts by SHA-256. In §1 the original 1961 article confirms Ehrenfeucht’s example on pp. 17–19. Martin and Pour-El’s p. 205 gives the finite-extension theorem and the start of its proof. The later passage in that proof identifying the signed propositional pair still requires inspection. Ershov’s 1977 monograph gives the numerical fixed-point theorem on pp. 161–162. The theorem page in the cited 1975 German edition remains open. The application table locates 24 uses of external results or other mathematical inputs in Lean, with the checked expression, its direct imports and the source digest. [Citation uses](SOURCE_USES.tsv) · [Three citations in §1](OPEN_CITATION_SOURCES.md) · [External theorem applications](EXTERNAL_LEAN_APPLICATIONS.tsv)

Passages 215–219 cover the stage test, Lemma 6.1, its proof and the identity program. The equational construction is indexed by the original system and deduction numbers. Its proof records which PA judgments hold for every internal parameter and which comparison with Montagna is still open. Passages 370–373 give the statement, program, categorical assignment and independence argument of Theorem 8.6. [The computation rules](EQUATIONAL_NUMBERING.md) · [The search and its standard fibers](NATIVE_SIGNED_SEARCH.md)

## Correspondence for individual clauses

The clause ledger names proof revision `a9d0fdaef418750ba4ee889b17cb961857755160` and the second reader’s earlier audit at `d4c38076c56c04720c20d27bf6a9f4f4c6e0479a`. Both have the published v197 LaTeX tree. Of 4,079 sentence and display entries, the reader assessed 3,488 as mathematical clauses. Each entry gives the printed words, the containing passage, the TeX lines and their SHA-256. The passage and numbered-result entries supply the surrounding hypotheses. [Clause ledger](ASSERTION_CORRESPONDENCE.json.gz) · [Numbered results and passage index](PASSAGE_INDEX.json.gz)

All 684 Lean files cited at the reader’s direct proof sites have identical Git blobs at the two revisions. Each of the 19,819 associations was checked against its actual source line. They identify 3,635 distinct sites. Each association keeps the reader’s description of what the proof step supplies. A site can supply an intermediate implication or identify a hypothesis still requiring a witness. [Original reader report and tables](../V197_WSL2_AUDITS/READER_TWO_D4C38076.zip)

The ledger also locates all 162 supplementary declarations from the reader’s working files in the production sources, including the renamed section and total-category lemmas. These declarations concern 147 clauses. A further 46 declaration headers identify proof steps for the first successful computation stage, the disagreement between two raw deductions, the public substitution tag and the signed proof search. The receipt index gives a digest for each of 29 focused reports. In the introduction, A0190 and A0202 still require pages from the cited editions. The original pages and proof for A0241 have been checked. In the subsequent citation reading, the readers checked the 1968 opening and the 1970 definitions for A1945 in §8.3. The detailed 1968 passage remains to be inspected. [Promoted constructions](ASSERTION_CONSTRUCTIONS.md) · [Citation evidence](OPEN_CITATION_SOURCES.md)

To follow a clause, look up its `id` under `clauses`. Its `passage` selects the file and context in `passages`. Each entry under `inferences` refers to a scope and an assessment in `descriptions` and to its proof addresses in `sites`. References under `production_proofs` and `additional_proof_sites` select `promoted` and `additional_sites` respectively. Array indices start at zero. The compressed ledger has SHA-256 `93c2a262cf5d1c3b11454f8ef5211fe1d54d4c4239764408ffa2bbe6331e6a61`.
