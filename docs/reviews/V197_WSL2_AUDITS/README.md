# Independent readings of CEI v197

## Full replay and independent audits of the proof candidate

Both readers examined manuscript v197 and proof commit `dd149268c7c417fe7f9cfb5382d332972a610bd7`. Each reconstructed the abstract, Preface, §§1–10 and Appendices A–E from the 26 TeX inputs before consulting Lean or the correspondence. Each accounted for the 79 numbered results, three definitions, 3,488 mathematical clauses and 140 citation occurrences. The second reader sealed the independent mathematical comparison before reading the first report. Both checked the final kernel receipt against the same proof commit. [Tested correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/dd149268c7c417fe7f9cfb5382d332972a610bd7/FORMALIZATION_STATUS_V197.md) · [Full serial replay](../V197_WSL2_DEVELOPMENT/EDITION_REPLAY_DD149268.json.gz) · [Command logs and dependency pins](../V197_WSL2_DEVELOPMENT/EDITION_COMMANDS_DD149268.tar.gz)

| Independent reader | Mathematical errors | Ambiguities | Lean omissions | Proof gaps | Evidence |
| --- | ---: | ---: | ---: | ---: | --- |
| First | 0 | 0 | 0 | 0 | [Report](dd149268/reader-one/REPORT.md) · [Assertion and citation records](dd149268/reader-one/EVIDENCE.zip) |
| Second | 0 | 1 | 0 | 0 | [Report](dd149268/reader-two/REPORT.md) · [Independent records and reconciliation](dd149268/reader-two/EVIDENCE.zip) |

| Reader | Report SHA-256 | Evidence ZIP SHA-256 |
| --- | --- | --- |
| First | `c817d476859051071864cc24fd00530b30dfb405b6cfe6fc43fb0b7080647156` | `b172ec94db56575ae9778f04260ba0a4c2589eb9de2df8cb3238ef6f5892387a` |
| Second | `0ad885b1aa0c2a96534f855bd049f586102f2a7af4cae9827a0be68eee937591` | `a2cb09954b91845b6d6fb6553f37912aa050796963110cb97c87d0b7de5eacf3` |

**The clean-report count at this commit is 0 of 2.** Both readers still need three passages from the cited editions. These are the fixed-point theorem in Ershov’s 1975 German article, the signed propositional construction in Martin and Pour-El (1970), pp. 206–209, and the detailed enumeration of axioms and rules in Pour-El (1968), after p. 56. The readers identified the mathematical support available for each comparison and the pages they inspected. [Citation evidence and page locators](../V197_WSL2_DEVELOPMENT/OPEN_CITATION_SOURCES.md)

Both readers found proofs of Lemma 6.1 and Theorem 8.6 for the explicit computation test and output reader. The first reads the instruction to use the defining PA formulas as determining the intended choice. The second finds that the reference to Montagna in §6.1 leaves the particular bounded formulas implicit. For a second ternary test `C : 𝚺₀.Semisentence 3` and binary reader `R : 𝚺₀.Semisentence 2`, a sufficient identification is `𝗣𝗔 ⊢ OriginalTrace.leastPresentationLaws C R`. It compares the first successful deduction and its output in PA. Agreement at every standard numeral admits a bounded test for which PA proves totality of no fixed program section. [Precise PA comparison and counterexample](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/dd149268c7c417fe7f9cfb5382d332972a610bd7/Lean/CategoricalEssentialIncompleteness/V46KleeneOriginalPresentation.lean#L197) · [Sentence assigned by the single search program](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/dd149268c7c417fe7f9cfb5382d332972a610bd7/Lean/CategoricalEssentialIncompleteness/V46KleeneOriginalProgramPairing.lean#L29)

## Earlier readings at d4c38076

Both readers reconstructed v197 before consulting Lean or the correspondence. Their reports cover the abstract, preface, §§1–10 and Appendices A–E. Both found open obligations at `d4c38076c56c04720c20d27bf6a9f4f4c6e0479a`. The count of consecutive clean reports at that commit is zero. [Tested correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/d4c38076c56c04720c20d27bf6a9f4f4c6e0479a/FORMALIZATION_STATUS_V197.md) · [Published manuscript receipt](../../V197_MANUSCRIPT_VERIFICATION.json)

| Reader | Reports inside the archive | Coverage |
| --- | --- | --- |
| First | `first-reader-evidence.md` and `whole-paper-d4c38076c56c.md` | The 26 TeX inputs give 792 passages, 79 numbered results and three definitions. The ledgers identify their statements and proofs, unnumbered inferences, declaration sites and 140 citation occurrences. Fifteen supplementary proofs have individual kernel records. [First report and evidence](READER_ONE_D4C38076.zip) |
| Second | `reader-two-findings.md` | The ledger gives individual judgments on 3,488 substantive clauses. It also records 436 structural items, 136 individually checked citation or attribution entries, 16 authorial or markup items and three entries with incomplete source access. The evidence includes the imports for 24 supplementary proofs. [Second report and evidence](READER_TWO_D4C38076.zip) |

Both readers identified the PA comparison for the computation numbering in Lemma 6.1 and the resulting choice of sentence in Theorem 8.6. The second also found the substitution-tag discrepancy in Proposition 6.7 on malformed input. Both dated the descriptions of proof status in Appendix E to the earlier revisions it cites. The original passages outstanding in §1 are Ehrenfeucht (1961), pp. 17–19, the theorem in the German publication of Ershov (1975), and the proof of Martin and Pour-El (1970), Theorem I. The ledgers identify the evidence from the other sources for these citations.

The first reconstruction has SHA-256 `7dd89f6b6428d1586a3f28b06763dad49c6eed50344d67b43a4f4ffc9dc50951` and the second has SHA-256 `8a31373e4d94c30fcd52c659fa371284c84dc6bc094422acd4a280c212b49668`. The second reader completed the independent reconstruction and clause judgments before seeing a summary of the first reader’s findings. The first archive has SHA-256 `44784346865e409a4e4fca4f9782232ef49cdd6d0446d9d8094a35ec9c9f9364` and the second has SHA-256 `61f97372ed8585a0c5998d14bce59297d40cb3c4cea75906bd7f0907aec4c43b`. Each archive includes its constituent files’ checksums.

## Manuscript reconstructions sealed before the proof candidate

Two readers reconstructed the abstract, Preface, §§1–10 and Appendices A–E from the 26 TeX inputs at `c54322a1bc2c2b6aecdc4a64bee0d972787d39fd`. Those files agree byte for byte with the published v197 sources at `65c9fe0b87aff149539bd8ea8c0aa83b5b8d2a6d`. Each reader sealed the reconstruction before checking the 140 citation occurrences across 54 works. The archives contain their own records, source locators and checksums. These reconstructions supplied the manuscript readings for the two reports on `dd149268c7c417fe7f9cfb5382d332972a610bd7` above. [Edition-specific citation findings](../V197_WSL2_DEVELOPMENT/OPEN_CITATION_SOURCES.md)

| Reader | Reconstruction manifest SHA-256 | Citation manifest SHA-256 |
| --- | --- | --- |
| [First reader’s records](FIRST_MANUSCRIPT_READING_65C9FE0B.zip) | `fe9ef5ba53c10a98880cae7e89d8116c82dd1230b43223765159d4b4bcc91ac8` | `baf8cd157f197151131f2608655867b98a9dc280db0422429d2564f0d5a90e23` |
| [Second reader’s records](SECOND_MANUSCRIPT_READING_65C9FE0B.zip) | `8f44b1d48537afe0df73093563227da1a612f4ccad24af02a2eb92ebfea3822a` | `5c3a23ff79f3708b3afc3af6022371a22a5fa7ef17e697b8c40edec0ac5a6fcd` |

## Focused review of the Kleene compiler

On 3 December 2026 UTC a reader examined the reverse translation from computation histories to Kleene’s equation systems in §§6 and 8. The archive identifies the 70 files read in the working tree based on `cf1db456605c9372be99de786f2d507a3c25dabb`. The reader reconstructed the PA argument for arbitrary internal inputs, including the order of the witnesses, soundness of the deductions and preservation of evaluation at the translated program. This source review found no missing inference for that translation. [Report, source snapshot and checksums](REVERSE_COMPILER_CF1DB456.zip)

For a separately specified bounded computation test $C$ and reader $R$, let $K_0$ test the least successful unary equational deduction and let $U_0$ read its output. To identify the individual accepted codes and their outputs one needs PA proofs of $\forall e,x,q\,(C(e,x,q)\leftrightarrow K_0(e,x,q))$ and $\forall e,x,q,y\,(K_0(e,x,q)\to(R(q,y)\leftrightarrow U_0(q,y)))$. The cited passages of Montagna and Rogers specify no numerical identification of this kind. Agreement on standard numerals alone does not imply it. The report distinguishes this issue from the PA statement about the least successful stage and specifies the weaker comparison sufficient there. Its SHA-256 is `2734f55a0c13e750deb2e1d89bf518f4a894d5987bc8e4c6fddcdfa943baaf3c`. The archive has SHA-256 `a973f2aff2b3bbd8ce4463195389112b15a7ea64687866e6e939a8068297dd1b`. [Lemma 6.1 and its proof](../../../manuscript/latex/sections/05-syntactic-recursion-category.tex#L41)
