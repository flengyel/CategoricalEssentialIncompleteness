# Sealed independent editorial report on version 111

The frozen version 111 has one minor galley correction and no substantive mathematical or historical correction identified by this editorial reading.

Signed by independent reader one, model ID gpt-6.1-sol, 2026-11-29T06:36:00Z. This report records my own assessment before access to earlier referee reports, peer reports, Lean source, or correspondence. I have read Appendix E as manuscript text. I have not inspected the linked Lean implementations. No project source or deliverable was modified during this reading.

## Frozen materials and identity

- The reviewed PDF is `build/v111-deep-edits/manuscript/logical_consequence_and_essential_incompleteness_v111.pdf`, 112 pages, SHA-256 `e5744cc0dd12e224c5b6723e50af3e9230eccafca7b46c1612cf2ea01ca61bbb`.
- The reviewed source archive is `build/v111-deep-edits/manuscript/logical_consequence_v111_source.zip`, SHA-256 `6178123af955502947a91a8da079b0b95a7772eb8f68f24f77319f27b751d267`.
- All 26 extracted TeX files in `build/v111-preface-release/archive/manuscript/latex` match their archive entries byte for byte. The existing compiled `main.pdf` has exactly the reviewed PDF hash. I did not perform an additional compile myself.
- The aggregate SHA-256 of the 26 TeX files, sorted by relative path and concatenated as relative-path bytes, NUL, content bytes, NUL, is `186f1e71a8b637cecdbb36b210fac25f61bfb6c23a6f9d638d0d693c3665c15f`.

## Required galley correction

Page 34, proof of Lemma 6.3, near the bottom, breaks the word “Equation” as “E-” followed by “quation” on the next line. This is visible in the PDF, rather than an extraction artifact. The source is `sections/05a-internal-syntax.tex`, line 94, beginning `Equation~\\eqref{eq:composition}`. Prevent this break or write “By (3), composition is preserved, and the graph of the identity on C represents [C]_T.” This is a typographical correction. It does not affect the argument.

No other correction is required by my reading. This conclusion has medium confidence as an exhaustive copyediting judgment. The individual checks described below have high confidence within their stated scope.

## Reading scope

I read the galley text through the abstract, contents, Preface, Sections 1–10, Appendices A–E, and all 47 bibliography entries, following the document's order in the main reading and returning to the specifically requested passages. This included theorem statements, proof prose, displayed formulas, and cross-reference context. Source inspection was used to resolve typography and notation. I independently reconstructed the arguments singled out below and followed the central diagonal and reduction arguments. This is an editorial reading, without a full formal audit of every categorical proof or an independent verification of every bibliography item against its publication.

For layout I inspected contact sheets covering every page and enlarged PDF renders of pages 4, 8, 10, 11, 34, 86, 87, and 106. Contact sheets establish pagination and gross layout, while the enlarged pages support the detailed typography findings. I found no clipped text, overlapping material, missing page, or illegible table in those inspections. A scan of text bounding boxes found no text block extending beyond the page width. The supplied build log contains no Overfull or Warning entry found by the check.

The document-order reading covered the following substantive transitions.

| Pages | Material checked | Editorial assessment |
| --- | --- | --- |
| 1–4 | Abstract, contents, Preface, acknowledgment | The construction's consistency qualifications are present. The Preface names the completion before stating its purpose. |
| 5–11 | Introduction and related work | The free-theory construction, diagonal comparison, associated slice category, and examples are distinguished. Historical Löb transition checked separately below. |
| 11–16 | Restriction notation and diagonal comparison | Composition order, zero assumptions, conditional summand reversal, and range conclusion are explicit. The proof uses a partial lift, as stated. |
| 16–26 | Internal theories, generation, translations, free adjunction | The consistency restriction in Pair_c, the extra syntax hypotheses, and the converse via Boolean valuation are stated. No antecedent or typing correction identified. |
| 26–30 | Categories over theorem objects | Parameter-dependent derivations and the point hypothesis for evaluation are explicit. The two adjunctions in Theorem 5.2 concern underlying partial-map categories, as stated. |
| 30–44 | Syntactic category, predicates, syntax, derivations | Program equality, predicate carriers, and initiality in parameter slices are kept distinct. The sole galley correction occurs on page 34. |
| 44–50 | Interpretation and soundness | The arithmetic model interpreting codes and the structure interpreting decoded sentences are explicitly distinguished on page 46. The ultrapower comparison retains its choice hypothesis. |
| 50–67 | Arithmetic incompleteness and numerical realization | The partial proof-search lift, standard-code reductions, indexed axiom family, and numeral-instance results retain their different hypotheses. The signed internal theory's consistency receives its own proof. |
| 67–75 | Miller sequences | Uniformity over all binary representations is explicit for values and domains. The separator depending on one representation is correctly distinguished from a common uniform separator. |
| 75–85 | Three-point construction and theories | Endpoint evaluation and the failure of the central evaluation to preserve the chosen Turing morphism are explained. The conservative first-order extension and its strict comparison with sentence erasure are compatible. |
| 85–94 | Appendix A | Syntax, admissibility, closure images, and signed finite supports were read. A.1 reconstruction appears below. |
| 94–101 | Appendix B | Componentwise images and partial maps, the universal diagram, frame, Turing evaluation, and splitting equivalences were followed editorially. |
| 101–104 | Appendix C | Domain restriction by K-c.e. sets is distinct from the ordinary partial-recursive extension. The missing conditional lift and absence of a compatible upper bound are explained. |
| 104–106 | Appendix D | Faithful all-model interpretation, quotient functors, empty standard domains, and numeral provability observation are distinguished. |
| 107–110 | Appendix E | Explanations agree with the printed theorem statements and hypotheses at the editorial level. External implementation claims were not audited. |
| 110–112 | Bibliography | Entries, numbering, author names as printed, and cited source labels were read. Historical sources below were checked directly. Other publication metadata and remote links were not exhaustively verified. |

## Independent reconstruction of A.1

The sufficient condition on pages 86–87 is coherent. It assumes sequential colimits commuting with finite limits in the already regular category with disjoint pullback-stable finite coproducts. Slice colimits are computed on underlying objects. Pullback can be expressed as a finite limit with a constant diagram, so the commuting hypothesis gives preservation of sequential colimits by every change-of-parameter functor. It also yields the corresponding finite-limit commutation in each parameter slice.

The syntax and list functors use constants, finite products, and finite coproducts. These preserve the relevant sequential colimits. For derivations, the arity-n summand is the finite-limit construction `R_n ×_{F^n} Q^n`, with conclusion induced by `q_n`. The n=0 case is the fixed rule object. Hence the finite sum of rule summands preserves the colimit of its initial chain. The shift of that chain identifies H of the colimit with the colimit, and the recursive maps into any H-algebra give its unique algebra morphism. Pullback preserves the ingredients, initial object, chain, and colimit, proving preservation under change of parameter.

This supplies all the initial algebras named in Table 1 under the stated sufficient condition. It does not assert that each concrete example has those colimits. The three example columns instead cite their direct constructions. No missing extra hypothesis or invalid inference was found in this sufficient-condition argument.

## D.2 distinction

Page 106 defines `E_T(c)` by provability of each standard numeral instance, with T assumed consistent and c.e. The observation is different from taking the standard truth set of the chosen Σ1 predicate. The sentence before it concerning empty standard domains and the construction in Proposition D.3 make that distinction substantive. For example, consistency of PA permits a consistent extension PA plus the false standard Σ1 sentence asserting a PA-proof of contradiction. Provability in such an extension cannot generally be identified with truth in the standard model.

The printed claims in D.2 are the correct ones. Proof enumeration gives c.e. membership. Provable equivalence makes the map independent of representative. Conjunction gives preservation of finite meets. Consistency gives preservation of bottom. Equation (37) expresses provability as the equality `c κ_n = κ_n` and then uses the faithful product interpretation over all models. The final sentence correctly quantifies over every model in the family. It does not claim preservation of joins or recovery of ordinary standard truth. No repair is needed.

## Historical transition and Preface

I checked the scanned Di Paola–Heller article at `historical_source_check/Paola-DominicalCategoriesRecursion-1987.pdf`, including the printed pages 595, 596, and 629 visually and their surrounding extracted text. Printed page 595 describes the formalized Löb theorem among the special axioms of diagonalizable algebras and GL. Printed page 596 describes the obstruction involving individual arithmetical terms and quantification. Printed page 629 explicitly reserves their incompleteness application for subsequent work. These support the Preface and the transition on manuscript page 10.

I independently opened the Berkeley dissertation PDF at `https://escholarship.org/content/qt3mn0c475/qt3mn0c475.pdf`. Its abstract states the Löb inference used in the manuscript. Printed page 48 supplies the functorial-semantics description of introspective theories, and printed page 82, Theorem 4.19, supplies the global-presheaf fixed-point conclusion and uniqueness. The manuscript's formulas on pages 10–11 match those claims. The two stages of the historical discussion are correctly attributed. I also checked Heller's introductory wording in the local scanned 1990 paper, supporting the Preface's example motivation.

The Preface's exact purpose sentence on page 4 is “The purpose of this monograph is to construct such theories internal to the recursion category itself.” Its referent “such theories” is qualified immediately beforehand as first-order theories in the restriction idempotent completion with the indicated positive and negative axioms. This is a clear local qualification. The statement of purpose is followed by the three examples, with the PA-consistency assumption expressly attached to the arithmetic example. No additional qualification is required there by this reading.

## Table 1 and PDF navigation

Table 1 on page 8 is legible. Its links resolve to the intended printed pages. In particular, the surrounding prose links Theorem 4.7 to page 23, Corollary 4.8 to page 25, Theorem 5.3 to page 29, and Appendix A.1 to page 86. The latter destination lands in A.1, the page carrying the sufficient-condition heading.

Within the table, Lemma 6.3 lands on page 34, Propositions 6.5 and 6.6 on pages 38 and 39, Theorem 6.9 on page 43, and Corollary 8.10 on page 66. The Miller column sends Proposition 9.5 to page 71 and Lemma 9.6 to page 73. The three-point column sends B.2 to page 95, B.3 to page 96, B.8 to page 100, and Proposition 10.7 to page 82. Section 6.2 lands on page 37. These are the intended hypotheses and constructions.

The PDF contains 779 internal links and 66 URI links according to the PDF inspection. Every internal link has a destination page within the 112-page file. This is a structural destination check, with semantic destinations checked in detail around Table 1. External URLs were not all fetched.

## Verdict

Accept at the editorial level after the page 34 word-break correction. No mathematical blocker emerged from the full text reading or from the independent reconstructions specifically requested. This report does not certify the complete formal correctness of the monograph or the Lean correspondence. The positive conclusions are limited to the editorial and targeted mathematical checks documented above.

Signed, independent reader one, gpt-6.1-sol.
Sealed 2026-11-29T06:36:00Z.
