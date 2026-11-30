# Findings and dispositions

M, R and W independently reconstructed Section 4 from the [same manuscript and PDF](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/166533fba26b3d35c7c59afde59ce0615827d214/manuscript/latex). On the question “Does Section 4 require any manuscript correction?” all three voted yes. Each found the nine mathematical results sound under their printed hypotheses. All five findings by the writing referee and the two each by the mathematical referees are accounted for below. Several concern the same passages.

| Seat and assignment | Independent filing | Challenges, dispositions and replies |
|---|---|---|
| M, category theory and universal properties | [Initial report](m-initial.md) | [Exchange](m-replies.md) |
| R, logic, recursion categories and finite consistency | [Initial report](r-initial.md) | [Exchange](r-replies.md) |
| W, mathematical writing and proof exposition | [Initial report](w-initial.md) | [Exchange](w-replies.md) |

### Disposition of the findings

| Finding | Action and reason |
|---|---|
| M/F1 and R/F1, Proposition 4.1 | Correct the conjunction introducing the extension of the range functor by chosen splittings. |
| M/F2 and W/F2, the list construction cited in §§4.1 and 4.6 | Replace the link in the Maietti bibliography entry with the published article. Immediately before §7.1, printed p. 70 states that a regular locos suffices. The linked author version omits that sentence. The mathematical citation to the observation and to Propositions 7.3 and 7.5 stands. |
| R/F2 and W/F1, the comparison after Corollary 4.3 | State Visser's theory and signature assumptions, and state the two separate hypotheses in the Kirst–Peters argument. Retain the example of a proper subobject containing every global element. |
| W/F3, Proposition 4.6 | Put the direction of commutation and the direction of the natural transformation before the diagram. The top-to-bottom composites agree. In the other direction there is the factorization into the chosen generated theory. |
| W/F4, Theorem 4.7 | Begin the extension construction with any object of the total category. The construction applies to the target's sentence object before proving that the right adjoint lands in the category of pairs. |
| W/F5, the comparison immediately before Theorem 4.7 | Identify Voutsadakis's categories and the extension of an assignment to formulas, followed by the signed conditions for the extension to be a theory morphism in this paper. |

M/C1 and R/C1 challenged the wording W initially proposed on Kirst and Peters. In their Theorem 20 the given formal system strongly separates the diagonal pair. Their enumeration axiom supplies the divergence argument in Fact 19. W sustained the challenges and both challengers accepted the disposition. M/C2 and W/C1 corrected the location of Visser’s Lemma 23 in R’s review from §3.4 to §3.5. R sustained the correction, which both challengers accepted. No challenge remains outstanding. Every required filing arrived and each participation score is zero.

### Additional proof clarifications

The revision names the decidable equality on the variable object used in the forward list construction and the parameter-stable initial syntax assumed in the converse. It names the restriction idempotents for provability and refutability where Corollary 4.3 applies before a splitting is chosen. In Corollary 4.8 the binary join pulled back along the atom constructor is a regular image of a copairing. Both ingredients are stable under pullback. Proposition 4.9 identifies the two morphisms from the theorem–refutation intersection to the theorem subobject and the common cover on which soundness applies. The source of that cover is initial and its image is the entire intersection. The detailed construction of the list valuation remains in Appendix A.7.

The [preassigned questions](assignment.md) included all nine numbered results, the list-algebra construction and converse, and the literature comparisons. The [uniform draw](draw.json), taken after all three independent reports arrived, selected question 8. A fourth reader checked it against the frozen originals before reading any of the three filings. The positive support lists concatenate over the common parameter. Disjointness excludes negative labels without a test for membership in either axiom subobject. Pullback and composition of regular epimorphisms give a common cover and its regular image. This agrees with M/Q8, R/Q8 and W’s eighth check. [Independent derivation](spot.md)

This is the first review of Section 4 in this sequence. The [coordinator’s proof notes](coordinator.md) identify the dependencies and original sources. The [mathematical](revised-math.md) and [writing](revised-writing.md) rereadings check the applied changes. On that rereading, W/A1 specified the finite variable contexts in Voutsadakis’s assignments, and W/A2 and R/Rev1 distinguished the two constant morphisms from the cover from the two coproduct injections with source $1$. Both corrections were applied. Both readers accepted the revised text. The existing open formalization obligations include constructing the general syntax and derivation package from parameterized lists, the converse construction of lists from initial syntax, and the parameterized finite truth-table argument for Proposition 4.9. [Correspondence table](../../../FORMALIZATION_STATUS_V111.md)
