# Findings and dispositions

The three readers independently reconstructed the nine numbered results at manuscript commit af3c88a02dbb7f41ea57476ccf2dedc360455cfb. Their votes were 3–0 that the statements and proofs need no mathematical correction and 3–0 that the opening of §4.6 would benefit from an explanation of the partial-inverse hypothesis.

| Result | Scope of the conclusion checked |
|---|---|
| Proposition 4.1 (p. 17) | To prove range preservation, a chosen splitting sends an arbitrary target restriction idempotent fixing the interpreted morphism to one fixing the original target morphism \(Ff\). Leastness gives the required bound. The image factorization then carries interpreted theorems into the specified validity subobject. |
| Theorem 4.2 (p. 17) | The lifted partial morphism reversing the two summand tests gives a total family on which the two inverse images vanish. Range agreement handles their join. The hypothesis \(F(1_U)\ne0\) makes the range nonzero. |
| Corollary 4.3 (p. 18) | Pullback along a total morphism preserves top. The stipulated preservation of binary joins makes the pullbacks of a complementary separator complementary. The example of \(G\)-sets shows why the properness of the join need not exhibit an independent global sentence. |
| Theorem 4.4 (p. 19) | Axiom introduction and leastness give the idempotent generation operation. Its reflection is on the order of subobjects. First taking the regular image gives the adjunction from the whole slice. |
| Theorem 4.5 (p. 20) | Pulling closure back along the rule witnesses gives a closed theory. Direct image followed by generation is left adjoint to inverse image on theories and composes as stated. |
| Proposition 4.6 (p. 21) | The proof comparison gives the needed image inequality. The downward composites agree, once on subobjects and once on the slice. The upward comparison is a natural transformation. A right adjoint restricts when the stated adjunction on subobject orders exists. |
| Theorem 4.7 (p. 23) | A total assignment of sentences extends uniquely to the free syntax, including admissible substitution. The signed axioms characterize which extensions are theory morphisms. Pulling back a consistent theory along the evaluation translation proves that extraction lands in the stipulated category of pairs. |
| Corollary 4.8 (p. 25) | A complete consistent extension pulls back to a separator. A separator gives a Boolean valuation in which all seven logical schemes are true. Its true sentence fiber is a complete consistent extension. The equivalence assumes consistency of the generated theory. |
| Proposition 4.9 (p. 26) | Decidable equality on the atom object gives list membership. Induction on derivations in the slice with a list parameter gives soundness for every valuation compatible with the signed leaves. The two covers of the theorem–refutation intersection yield both derivations on a common cover. Opposite conclusions force that cover, and hence its image, to be initial. |

### Recommended clarification in §4.6

Keep the hypothesis of Theorem 4.7 in the form that the theorem uses. Immediately after the opening assumption of §4.6 one could add the following argument.

> Weak choice in the split restriction category \(\mathscr C\) implies this condition. Let \(m\) be monic in \(\mathcal D\) and suppose \(mu=mv\) in \(\mathscr C\). Since \(m\) is total, \(\bar u=\bar v\). Write this idempotent as \(ir\), where \(ri=1\) and \(i\) is total. Both \(ui\) and \(vi\) are total, so monicity gives \(ui=vi\) and hence \(u=v\). Thus \(m\) is a partial monomorphism. Weak choice gives a section \(s\) satisfying \(ms=\bar s\) and \(msm=m\). Cancellation gives \(sm=1\), as required.

This forward implication suffices for the application. A proof of the equivalence in §2.2 followed by a reference in §4.6 is an alternative. The [coordinator's derivation](coordinator.md) records both directions. The approved abstract revision uses the subobject correspondence to explain where the signed axioms come from. It does not presume that disjointness of the pair alone ensures consistency.

### Independent evidence

| Seat | Initial filing | Exchange |
|---|---|---|
| M, categorical algebra | [Ten checks](m-initial.md) | [Reply](m-replies.md) · [Disposition of W/C1](m-disposition.md) |
| R, logic and recursion | [Ten checks](r-initial.md) | [Reply and correction to the manifest count](r-replies.md) |
| W, mathematical writing | [Nine results and W/F1](w-initial.md) | [Challenges, replies and dispositions](w-replies.md) |

W/C1 and R-X1 concerned the amount and placement of the explanation. M and W accepted the narrower recommendation, and both challengers accepted the dispositions. All assigned readers filed; no stage incurred a silence penalty. The frozen input manifest has 28 entries, comprising the 27 files packaged in the source archive and the PDF.

After all three filings, one question was selected uniformly from ten preregistered questions. The draw selected question 4. A reader outside the panel independently reconstructed Corollary 4.3 and the \(G\)-set example, confirming the preservation hypotheses and the distinction between a proper join and an independent global sentence. [Assignment](assignment.md) · [Frozen input hashes](SHA256SUMS) · [Draw and filing hashes](draw.json) · [Independent check](spot.md)

This is a mathematical and expository review of Section 4. The correspondence records outstanding Lean obligations concerning parameterized lists and the generic finite-support soundness induction. [Correspondence](../../../FORMALIZATION_STATUS_V111.md) · [Manuscript-only receipt](../../V111_MANUSCRIPT_VERIFICATION.json)
