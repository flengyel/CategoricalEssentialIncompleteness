# Independent editorial reading of v111

The four requested statements are recoverable from v111, and the registration record confirms three registered theorems together with one registered definition. No correction is required to those statements within this editorial reading.

## Reader and independence

Signed by registration_reader_two, OpenAI Codex gpt-6.1-sol, 29 November 2026.

I read the active TeX through the input structure of `manuscript/latex/main.tex`, including the four nested arithmetic inputs, the appendices, and bibliography. I reconstructed the four answers from that manuscript before consulting the historical Lean declarations. I read Knuth, Larrabee, and Roberts, *Mathematical Writing*, §1, in `build/v111-referees/klr.txt`, applying its requirements on stated hypotheses, defined notation, motivation, readable prose, and self-contained theorem statements. I consulted no other reader report, findings, correspondence table, or editorial correspondence before filing this report. The archived mechanical registration record was consulted as a primary record specifically requested for this reading.

## Identified artifacts

| Artifact | Identification |
| --- | --- |
| Frozen checkout | `/workspace/scratch/4d3197add26d/build/v111-registration-final` |
| Tested manuscript revision | `88e0884c175919aa835874243530f4eed2ec6ad5` |
| Entry point | `manuscript/latex/main.tex` |
| Published edition | *Logical consequence and essential incompleteness in recursion categories*, Version 111, 28 November 2026 |
| Published PDF | `manuscript/logical_consequence_and_essential_incompleteness_v111.pdf`, 108 pages |
| PDF SHA-256 | `e23fa5c206e925155a80bcb24f6683ca7c7dd5d60ab3c53776395872becd3486` |
| Source archive | `manuscript/logical_consequence_v111_source.zip` |
| Archive SHA-256 | `a423dc383ed2a0e617b055227bb4aa79c983b32483d7e942e4f2c3a2149ceff3` |
| Main TeX SHA-256 | `da8729cb8fa7b8ba41d64ee2b50fb4af73f3d05b1ba39b090e42abda6e5e854a` |
| Archived registration | `HEAD:docs/palomar/PALOMAR-2026-11-22-000009-v3/mechanical-report.json` |
| Registration source revision | `efda31344ec6420142468ab28af9d96deab571e7` |

`git rev-parse HEAD` gave the frozen revision above. All 26 TeX files reached recursively from the entry point were byte-compared with their corresponding entries in the published source archive and matched. The PDF digest and edition agree with `MANUSCRIPT_CURRENT.json`. I visually inspected published PDF pages 1, 4, 13, 23, 26, 64, 103, and 104. Page 4 is the preface, and its registration sentence reads “the three theorems registered in version 3.” The title, theorem statements, relevant quantifiers, arithmetic hypothesis, and Appendix E registration footnotes render legibly on the inspected pages.

## Answers reconstructed from the manuscript

### 1. The nonzero identity in Theorem 3.1

The hypothesis is specifically `F(1_U) ≠ 0`, equivalently the identity on `FU` is nonzero. The theorem first constructs a total `g` and proves

\[
(Fg)^*P=(Fg)^*N=0,\qquad
r(P\vee N)=0,\quad r=\operatorname{ran}(Fg).
\]

These conclusions are obtained before using the nonzero-identity hypothesis. If `r=0`, then `Fg=r(Fg)=0`. Since `Fg` is total, its restriction is `F(1_U)`, so `r=0` would imply `F(1_U)=0`. Thus the hypothesis makes `r` nonzero. Combining the nonzero range with its disjointness from `P∨N` proves `P∨N ≠ 1_{FU}`. This is the step needed to exclude complementary target separators and to obtain incompleteness in Theorem 4.2.

The condition concerns the image identity. Source nontriviality alone would leave open whether `F` collapses that identity. The lift condition supplies the diagonal equation, while the nonzero image identity supplies the properness conclusion. The statement and proof agree on this division of roles. Sources are §3.1, especially the final paragraph of its proof, and Appendix E.4. The published statement is on p.13.

### 2. Consistency of PA and use of the standard model

The consistency framing of Lemma 8.9 is legitimate as an external metatheorem. Its statement assumes that PA is consistent and concludes that the diagonal pair in the restriction splitting of `S_PA` is inseparable and its signed theory is consistent and essentially incomplete. Its proof uses `M=ℕ` in Corollary 7.3. In the ambient classical metatheory, the standard model supplies a model of PA and a nonzero interpreted identity, so this argument proves the stated conditional.

There is also a route that starts directly from the stated consistency hypothesis. First-order completeness supplies some `M ⊨ PA`. Corollary 7.3 applies to every such model and gives the same inseparability conclusion. The remainder of Lemma 8.9 proves the consistency of the signed theory by PA-provable finite-support Boolean evaluation of two derivations. The same valuation is used for both derivations. The positive labels from their joint support are true, and disjointness of the diagonal predicates makes every negative leaf true. The valuation therefore excludes simultaneous derivations of a sentence and its negation. Corollary 4.8 then supplies essential incompleteness.

The arithmetic comparison theorem, Theorem 8.3, additionally separates the interpretation of code objects from the interpretation of decoded sentences. `ℕ` and its ultrapowers interpret the codes and program graphs. A structure `K ⊨ Γ`, obtained from consistency by completeness, interprets the decoded sentences. This allows the theorem to cover every consistent c.e. arithmetic extension specified in its statement. The proof uses the validity subobject determined by `K` for soundness. Section 7.4 expressly distinguishes these two interpretations.

Appendix E.3 accurately describes the all-models finite-valuation argument and distinguishes the registered existential consequence from the full conditional Lemma 8.9. The published lemma is on p.64, and the explanation and registration footnote are on p.104.

### 3. The initiality quantifier for first-order presentations

A first-order presentation includes a choice of initial derivation algebra for **every axiom subobject** `A ↪ S_P` of its sentence object. Thus the derivation requirement has the form

\[
\forall A\in\operatorname{Sub}_{\mathcal D}(S_P),\quad
\text{a chosen initial }H_A\text{-algebra}.
\]

The definition appears in §4.4, and Theorem 4.7 repeats it explicitly for each presentation in `FO_V(𝒟)`. For the nullary-predicate family, it is quantified over every index object `X` and every axiom subobject of `S_X`. Syntax and variable-list initiality are separately required in every parameter slice. The parameter-dependent deduction hypothesis used for associated categories also ranges over every parameter `P` and every `A ↪ P×S` over `P`.

The printed statements preserve these distinct quantifiers. Theorem 4.7 on p.23 explicitly says “for every A ↪ S_P,” and the slice hypothesis is visible on p.26. Appendix A provides the syntax and inference constructions. After deriving this answer, I checked the historical source. `CEIPalomar.Calculus.initial` has type `∀ A, IsInitial (proofs A)`, and `NullaryPresentations.initial` takes both `X` and `A` as arguments. These agree with the manuscript reading.

### 4. The registered declarations at version 3

The v3 comparator names exactly **four selected declarations, comprising three theorems and one definition**.

| Kind | Fully qualified declaration | Content |
| --- | --- | --- |
| Theorem | `CEIPalomar.essential_incomplete_iff_inseparable` | For a nullary first-order calculus, disjoint subobjects with consistent signed theory give essential incompleteness exactly when the pair is inseparable. |
| Theorem | `CEIPalomar.boolean_assignment` | Every total Boolean assignment gives a closed, consistent, complete theory extending every signed theory compatible with that assignment. |
| Theorem | `CEIPalomar.exists_inseparable_example` | Existence of a regular, finitarily extensive category and a nullary first-order calculus with an inseparable pair and essentially incomplete signed theory. |
| Definition | `CEIPalomar.IsNullaryCalculus` | The predicate that the calculus is the value of a family of nullary first-order presentations with the specified variable object. |

I checked the `theorem_names` and `definition_names` arrays in the archived v3 mechanical report and in `Lean/comparator.json` at `efda31344ec6420142468ab28af9d96deab571e7`. They agree exactly. The archived record reports `status = pass`, `stage = complete`, checked at `2026-11-22T14:33:21Z`, and identifies that same source commit. I then read the historical `CEIPalomar/Challenge.lean` and `CEIPalomar/Solution.lean` to identify the selected declarations' kinds and statements.

The source also contains supporting declarations, including `pa_diagonal_witness`. The selected registration scope is determined by the comparator arrays above. The registered existence theorem has an existential conclusion. Its solution supplies the PA predicate category and its diagonal subobjects as the witness. The full conditional statement of Lemma 8.9 appears separately as `ArithmeticSignedTheory.printed_statement`, as Appendix E's footnote explains.

The sentence on p.4 counts the three registered theorems accurately. A count of the selected registered declarations is four. Appendix E connects the three theorems to Corollary 4.8, the Boolean extension, and the existential consequence of Lemma 8.9.

## Section coverage

The following coverage is an editorial reading of the complete active TeX, including proofs, remarks, examples, and related-work prose. The entries identify the matters followed through each part.

| Part in recursive reading order | Coverage |
| --- | --- |
| Preamble, abstract, preface, contents structure | Version identity, declared notation, principal claims, three examples, registration wording, and acknowledgments. |
| §1 Introduction, all subsections | The signed-axiom motivation, generated theory and universal property, diagonal comparison, category over a theorem object, all three realizations, hypotheses table, and the complete related-work discussion. |
| §2 Categorical preliminaries | Restriction and range identities, splitting and subobjects, products and coproducts, functor preservation, local connectedness, weak choice, and Turing universal properties. |
| §3 Diagonal comparison | Theorem 3.1 and its complete proof, lifted separators, source conditionals and disjoint joins, and the Di Paola–Heller reconstruction. |
| §4 Internal theories | Generated sentence domains, interpreted theories, soundness, logical comparison, source inseparability, generation reflection, translation Galois connection, change of ambient category, free first-order adjunction, and the signed-theory equivalence. |
| §5 Theory extensions | Partial slices and Turing structure, postcomposition and its adjunctions, evaluation at a logical theorem, and both directions of associated essential incompleteness. |
| §6 Syntactic recursion category | Formal objects and coding, arithmetized evaluation and parameterization, uniform graph equality, range calculation, predicate-category equivalence, regularity and coproducts, parameter-stable syntax and lists, substitution, and derivation initiality and generation. |
| §7 Interpretation and soundness | Model range functors and conditionals, total regular interpretation, semantic substitution, seven logical schemes, standard-code soundness, ultrapower preservation, comparison, and soundness. |
| §8 Arithmetic, including all nested inputs | Diagonal representation and proof-search lift, internal arithmetic comparison, classical inseparability, indexed arithmetic theories, fibers and initiality, uniform independent sentences, full numerical realization and proof-code comparison, numerical incompleteness, numeral-instance pair functor, signed internal theory, and associated categories. Nested files `08a`, `08b`, `08c`, and `08d` were all read. |
| §9 Miller sequences | Representation-invariant computation and unanimity, Turing structure, cut reduction and inseparability, total-category realization and parameterized deduction, real-closed-field theory, and associated categories. |
| §10 Three-point space | Cosheaf diagram presentation, universal object and frame, complementary conditionals, evaluations, component Turing properties, propositional syntax and derivations, theorem images and consistency, endpoint incompleteness, first-order realization and conservativity, and associated categories. |
| Appendix A | Categorical hypotheses, Boolean operations, parameter stability, named syntax, occurrence lists, admissibility and substitution, inference functor, image closure, first-order and propositional theories, and regular-image/range comparison. |
| Appendix B | Cosheaf equivalence, regular/extensive diagram category, partial-map structure, local connectedness, dominance and frame, explicit Turing morphism, splitting and Karoubi equivalence, and distinction from numerical recursion. |
| Appendix C | Entire missing-lift counterexample, relative domain construction, Turing property, separator, nonrecursive conditional, and failure of a common upper bound. |
| Appendix D | Faithful family of interpretations, theory-extension square, preservation of inseparability, numeral-instance observations, and the standard-model theory comparison. |
| Appendix E | All seven explanatory subsections, their formulas and proof references, and the registration footnotes. |
| Bibliography | All entries read for identification and their connection to the manuscript prose. |

## Checks, result, and limitations

The performed checks comprise recursive source reading, archive/source byte comparison, edition and digest identification, selected published-PDF visual inspection, direct reconstruction of the four requested statements, and comparison of the reconstructed registration scope with its archived comparator and selected historical Lean declarations. The four requested points agree across the checked artifacts. I found no required correction to them.

This report has editorial scope. It supplies no whole-paper kernel receipt, assertion-by-assertion formal correspondence audit, new Lean build, or independent source verification of every bibliography attribution. The registration's historical `pass` is reported from the archived primary record. Those limits prevent treating this report as a whole-paper formal-audit clearance or as a consecutive clean formal-audit report under the repository's broader standing audit instructions.

The frozen repository was not edited. The checkout already had an untracked `docs/reviews/V111_CONSECUTIVE/registration/` directory when its status was checked. Its contents were not opened. This report and the temporary PDF renders were written outside the frozen checkout.

**Signed** registration_reader_two — OpenAI Codex gpt-6.1-sol
