# First-review findings in the revised manuscript

The review of the preceding manuscript is recorded at `f2d05f5c`. Commit `cb3bd9ed4642ed1995894284f02730d7e486d4da` applies its approved 14-hunk patch. The patch and the initial, challenge, disposition and reply filings distinguish the accepted repairs from alternatives considered during the review. An item marked *open* below appeared in that earlier review and was outside the approved patch. It was not rejected by the author. [First report](../V111_MATHEMATICAL_LANGUAGE/README.md) · [Applied patch](../V111_MATHEMATICAL_LANGUAGE/suggested-edits.patch)

## Disposition of the first panel’s findings

| First-review issue and source | Disposition at the reviewed commit |
| --- | --- |
| §1, “object in its own right”; §1.1, “ordinary” first-order language | Applied. The restriction idempotent determines the object of the completion; the example names the first-order language directly. |
| §1.1, “carries … into”; W1/F8, W2/F3 | Applied after challenge. The restricted sentence morphism factors through the target theorem subobject. A test at global elements would be weaker in general. |
| §1.2, “shows why the lift matters”; M/F1, W1/F5 | Applied after challenge. The target has a separator and no conditional with its prescribed inverse images lifts. |
| §1.4, repeated examples before Table 1; W1/F1, W2/F4 | Applied. The links to §§9.3, 10.3 and 10.4 are retained. |
| §4.4, repeated justification of leastness after Theorem 4.4; M/F3, W1/F4 | Applied. The poset formulation remains. |
| §§4.4–4.6, “Extensivity gives equality” and “Initiality puts the fold in this subobject” | Applied. The two reverse inclusions are attributed to axiom introduction. The substitution fold factors through the inclusion of the indicated subalgebra. |
| §8.2, “in its respective slice category”; W2/F5 | Applied. The displayed morphism types still identify the slices. |
| §8.3, “have disjoint truth sets”; W2/F6 | Applied. The proof uses truth in a chosen model of the presentation to exclude simultaneous success of the standard proof searches. |
| Appendix A.7, “the filtered list” as the middle part; M/F4, W1/F3 | Applied after challenge. The middle list of lists is the singleton containing the filtered list, including in the empty case. |
| Appendix C, second proof excluding the lift of the section; M/F5, W2/F12 | Applied. The section and its subsequent application remain. The general argument includes the section. |
| Appendix E.7, “take a derivation whose conclusion is a sentence to its conclusion” | Applied. The guide gives the conclusion morphism on derivations ending in sentences. |
| Abstract and preface, “This monograph aims to realize their objective”; W2/F1 | The proposed removal of the historical opening from the abstract was withdrawn. The preface-only cut remains an option. |
| Abstract, “assemble into a left adjoint”; W1/F6, W2/F2 | Open. The previous review gives an optional sentence and its comparison with the author’s approved arXiv text. [Abstract comparison](../V111_MATHEMATICAL_LANGUAGE/abstract-option.md) |
| §1.5.3, “propositional-logic-like”; M/F2 | Retained as a defined term in the cited article. Adding attribution at the sentence remains optional. |
| §§1.5.3, 8.1, repeated general statements of Smullyan’s Theorems 22 and 23(b); M/F6, W1/F2 | Open. The narrow recommendation abbreviates the second general account of strong separation. The distinct definability and coding conditions and the arithmetic application must remain. |
| §8.4, “gives a path, computing”; W2/F7 | Open. The corrected replacement processes the ordered premises, records the rule edge with its residual stack **and appends the conclusion**. |
| §9.3, “its representing program exactly that halting domain”; W2/F8 | Open. Identify the source carrier and its membership test in each of the two conversions. |
| §10.3, “joins the last … formula trees”; W2/F9 | Open. The recorded atom label supplies the new formula in the nullary case. |
| Appendix B.3, “the resulting pair” twice; W2/F10 | Open. Write the tuple regrouping explicitly. |
| Appendix C, “Necessity of section lifting for inseparability”; W2/F11 | Open. Specify that the counterexample concerns the comparison theorem. |
| Appendix E.7, “The comparison with finite Hilbert proofs” and “The comparison of proof objects”; W1/F7 | Open. The accepted derivation-conclusion edit above concerned a different sentence. |
| Consistency of the signed theory; M/F7 | Retained. The condition on the variable object differs from decidable equality on the object of atoms. |

## Other first-review findings

The supplementary reports contain further suggestions beyond the 14-hunk patch. The following passages should count as previous findings if they recur in the second review.

| Source | Passages previously identified and still available for consideration |
| --- | --- |
| [Vocabulary](../V111_MATHEMATICAL_LANGUAGE/lexical.md) | §5 opening, “lets us evaluate” (pullback along a point); §5.3, “places every derivable formula” (factorization of the conclusion morphism); §7.2, “work along the equivalence” (identify the composite functor); §7.4, “places the regular image … inside” (regular image inequality); §9.1, “works for every” (uniform oracle computation with a common output). The earlier note on “disjointness and extensivity” in §4.6 also remains optional. |
| [Repetitions in the general sections](../V111_MATHEMATICAL_LANGUAGE/repetition.md) | §§1.2 and 3, definition of a conditional and its two ordered inverse images; §§1.4 and 8.1, arithmetic lifting argument; §§4.3, 4.6 and 10.4, separator pullback; §§7.3 and 8.1, arithmetic signature, sentence guard and proof object; §§4.3 and 8.5, splitting preserves the idempotents and their complements; §8.2, induced equivalence of derivation-algebra categories and initiality. |
| [Repetitions in the comparisons and applications](../V111_MATHEMATICAL_LANGUAGE/repetition.md) | §§1.5 and 8.6, precompleteness and Bernardi’s example; §§1 and 1.5.3, the search for opposite assertions; §§9.3 and 9.4, the half-cut reduction; §10 and B.4, fullness and Turing universality; §§4.6 and E.2, the forward pullback. The ordered-premise traversals in §§6.4, 8.4, 9.3 and 10.3 were already compared. The local naturality, oracle uniformity and atom-label arguments are substantive. |
| [Appendix findings](../V111_MATHEMATICAL_LANGUAGE/appendix-notes.md) | A.1, “Give a valid cons” (name the recognized constructor and true fiber); A.3, projections of the algebra morphism in substitution; B.2, specifying the domain of a partial function twice; B.3, “internal semigroup … with associative multiplication”; D.3, “the indicated common objects”; E.3, “the resulting list” (introduce it at concatenation). |
| Comparisons retained | The three applications of the slice theorem have different hypotheses or consequences; numerical search selecting an actual section and Miller search with oracle-dependent witnesses cannot be interchanged. Keep the first-order and propositional finite-support arguments where calculus, parameters or descent differ. In §7 and D the distinct functors and comparisons justify restating their properties. |

## Independent check for literal repetition

I compared runs of consecutive tokens in the revised mathematical prose, treating line breaks uniformly and retaining mathematical words and symbols in the comparison. All 26 TeX source paths were inventoried; the active front matter, sections and appendices were searched, with the layout driver, macro definitions and bibliography excluded from the phrase comparison. I inspected the strongest neighboring matches in their source paragraphs. The longest cross-section matches in §§1.2/3 and §§7.3/8.1 were already reported. The following local pairs are distinct from those previous findings.

| Revised-source locations | Context and possible edit |
| --- | --- |
| §6.3, p. 39, `sections/05a-internal-syntax.tex` 522–531 | The definitions of lifted implication and lifted quantification both say “composed with the unique morphism to $1$.” Keep the two types and each success restriction. After them give a single failure instruction, “On each remaining summand, use the unique morphism to $1$ followed by $\mathrm{fail}_{\Phi}$.” This includes all three failure summands of lifted implication and the one of lifted quantification. |
| §10.2, p. 74, `sections/09-three-point-space.tex` 199–210 | The type and theorem citation for the Turing morphism $\tau$ appear twice in eight lines. The first occurrence defines $\tau_j$ for **all three** vertices; the proposition proves universality **only at the endpoints**. A one-sentence definition “Write $\tau_j=E_j(\tau)$ for $j=0,1,2$” can precede the full proposition, which retains the type and citation. The later discussion uses $\tau_0$. |
| §§4.4, 4.6 and 7.3–7.4 | The repeated first-order syntax hypotheses and the hypotheses “proper ultrafilter on a nonempty set” and “computably enumerable set of arithmetic sentences” occur at self-contained statements. The repeated wording by itself gives no reason to delete them. |
