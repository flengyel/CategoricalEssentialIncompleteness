# Second independent whole-paper reading of manuscript v107

Florian Lengyel's *Logical consequence and essential incompleteness in recursion categories* was tested at `569f67d655e9c7024a0b6637ca707d43ac745bd4`. The v107 PDF spans 107 pages and has SHA-256 `6fe6733a9266563a5a18c36ce06b127cfc11200f5f3934426b27221ac63794fc`. I read the PDF and all 26 TeX files in recursive input order, then froze my reconstruction before checking the correspondence or Lean. [Reading evidence](EVIDENCE.zip) · [Whole-paper correspondence at the tested commit](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/FORMALIZATION_STATUS_V107.md) · [Full serial kernel receipt](../../../V107_WSL2_LEAN_VERIFICATION.json.gz)

| Scope | Mathematical errors | Ambiguities | Lean omissions | Proof gaps in the paper |
| --- | ---: | ---: | ---: | ---: |
| Frozen v107 candidate | 0 | 0 | **1** | 0 |
| With the readers’ supplemental proofs | 0 | 0 | **0** | 0 |

The one frozen-source omission is the unnumbered result in §2.1 identifying restriction idempotents at a fixed target with the subobjects represented by restriction monomorphisms. The corresponding two-reader clean count for this candidate is zero. The three theorems selected by the Palomar configuration have their own checked proofs. The release instruction requires two clean reports on the submitted revision before private intake. [Printed result](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/manuscript/latex/sections/02-categorical-preliminaries.tex#L79-L90) · [Comparator selection](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/Lean/comparator.json)

## Scope of the comparison

| Passage | Statement or inference checked |
| --- | --- |
| Abstract, preface and §1 | The signed free theory, each of the three existence/applicability claims, the domains separated by a conditional, and the quantifiers on assignments and parameter families. |
| §2 | The order on splitting domains, its precise image among total subobjects, partial inverses, the two completions, join preservation, and the product counterexample. |
| §3 | Source Turing parameters and lifted target conditionals give the crossed pullbacks needed to annihilate the two domains. |
| §4 | Domain interpretation, consistency, inseparability of extensions, generated theories, logical translations, the signed unit/counit and the complementary Boolean extension. |
| §5 | Retractions and partial-slice adjunctions, their range/terminality assumptions, arbitrary varying extensions and evaluation along a logical point. |
| §6 | The two syntactic presentations and their graph congruence, the search construction, total splitting, finite syntax and proof initiality over all parameters. |
| §7 | Interpretation in nonstandard arithmetic models, semantic substitution, soundness on standard codes, and transfer along the ultrapower comparison. |
| §8 | The diagonal arithmetic reduction, uniform choice of an independent sentence before testing consistency, indexed axiom fibers, numerical tuple realization, common support of two internal PA proofs, and the associated slice. |
| §9 | Existence of the Miller fixed point with the printed oracle hypotheses, separation by individual oracles versus uniform reduction, field axioms, semidecidable atom objects and arbitrary-axiom proof algebras. |
| §10 | Endpoint and central evaluations of the specified Turing morphism, compatible extensions, undecided endpoint atoms, conservative erasure, unrestricted coefficients and theory extensions. |
| Appendix A | The named-variable free-for and capture tests, their subobject pullbacks, first-order schemes, and image/leastness argument under the regularity hypotheses. |
| Appendix B | Cosheaves for all covers, the whole-open counterexamples, diagram regularity, coding, the fixed evaluator and both idempotent-completion equivalences. |
| Appendix C | The faithful range functor, the missing section, failure of a common upper bound and the nonrecursive separating test. |
| Appendix D | Countable separating models, faithfulness, theory extension, numeral instances, local connectedness and the standard true-theory example. |
| Appendix E and references | Seven proof explanations, 21 historical-tag Lean source anchors, and each of the 43 primary works cited in the paper. |

The numbered register identifies 80 environments, including three definitions. I checked 868 declaration occurrences across 369 frozen Lean files against the elaborator’s source positions and resolved 11 whole-module references. The archive contains `BLIND.md`, both blind indexes, the statement and passage correspondence, the primary-source comparisons and the hashes of the 21 Appendix E targets. It also contains the independently sealed findings and the subsequent reconciliation. [Reading evidence](EVIDENCE.zip)

## Independent findings and reconciliation

I sealed my findings under SHA-256 `7f1b56320d09c0f1793a9e41a4d2760953546d633d3215e02bd61538bf3bb557` before checking the first reader’s `ccb78ef30eebd7baaf2677a88a89f4c0cfd8f2399b74338ae820031db148a4a6`. Both readers identified the scope difference in §2.1. My sealed zero count included the new proof in my evidence. The first reader counted one omission in the original candidate. The two rows above separate those scopes.

`RestrictionSubobjects.orderIso`, `domain_le_iff` and `domain_surjective` assume that every total monomorphism in the category admits a partial inverse. The manuscript’s order isomorphism onto the **represented** subobjects assumes only that restriction idempotents split. Its criterion for covering **all** subobjects concerns monomorphisms into the one object under consideration. I checked the original splitting, monicity and partial-inverse lemmas and the other generic candidate sources. Neither the unrestricted represented-subobject isomorphism nor its fixed-target coverage criterion has a proof at the printed hypotheses in the frozen tree. The two readers independently constructed both parts and checked them with the permitted axioms. [Frozen theorem](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/Lean/CategoricalEssentialIncompleteness/V46RestrictionSubobjects.lean#L32-L127) · [Second reader’s supplemental proof](RepresentedSubobjects.lean.txt)

The revised closed assignment extends on terms and all formulas by the original `NullaryInterpretation.translation` and `translation_unique`. The two §1.2 inequalities and the opposite summand fibers are explicit in `comparison_zero_inverse_images`. The relative rule-object diagrams, parameter equations for both ordered premises, and evaluation of an arbitrary closed slice theory account for §1.3. For the comma initiality and the separate Janiczak inference I also replayed three proof files already included in the frozen Git tree. They establish initiality of the actual unit, complete consistent signing for every separator, and the c.e. criterion on the actual signed axioms. The six new checks in my original evidence and the four post-seal replays are recorded separately in `supplemental-kernel.json` and `reconciliation-kernel.json` in the archive. [Full translation](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/Lean/CategoricalEssentialIncompleteness/V46NullaryLogicalInterpretation.lean#L73-L108) · [Frozen proof for full signing](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/569f67d655e9c7024a0b6637ca707d43ac745bd4/docs/reviews/V103_WSL2_AUDITS/reader-two/SignedCompleteness.lean.txt#L280-L292) · [Reading evidence](EVIDENCE.zip)

## Verification at the tested commit

I independently unpacked the actual v107 receipt from the serial `bash scripts/verify-wsl.sh` run on the tested commit. It records 2,101 successful commands, including 2,093 strict file checks, 1,174 current audited modules, 35,112 current declaration reports and 1,274 retained declaration reports. The 16 pinned dependency worktrees agree before and after the run. I recomputed all logged command and output hashes, the 2,745 frozen input digests and Git blob identities, the 11 additional input digests, both axiom tables and the native wrapper log. All reported axioms are among `propext`, `Classical.choice` and `Quot.sound`. The manuscript copy and archive checks passed. The wrapper exited 0. [Full serial kernel receipt](../../../V107_WSL2_LEAN_VERIFICATION.json.gz)

The compressed receipt has SHA-256 `8c50812aff4362764f162c75092525763758d905d902b09f4c89faca948368e8`. The embedded official JSON has SHA-256 `f9625f6525b11c19317d8b6408aeb633b71a161d0f2ff8b8924158aed05a3f73`. The archive contains my independent validation in `kernel-attestation.json`. The original run covers the frozen project. The represented-subobject proof is covered by the separate reader checks. [Reading evidence](EVIDENCE.zip)

An earlier wrapper invocation was interrupted after 222 successful commands. The receipt and the counts above describe the complete fresh run.
