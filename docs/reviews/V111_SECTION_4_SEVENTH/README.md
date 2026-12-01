# Seventh reading of Section 4

Both manuscript files changed. Three readers checked the nine numbered results, the constructions between them, and the dependencies in §§2–3 and Appendix A. All nine results hold under their stated hypotheses. The initial readings used commit `afab7c762247167d096534d021c5b26dfeef0ff7`. [§§4.1–4.3](../../../manuscript/latex/sections/03a-internal-theories.tex) · [§§4.4–4.6](../../../manuscript/latex/sections/03b-internal-adjunctions.tex)

| Result | What was checked or revised |
|---|---|
| Proposition 4.1 | Range preservation survives the chosen splittings. The image of the interpreted sentence conclusion factors uniquely through the validity subobject. The paragraph after the proof now names the regular category in which this factorization expresses soundness. |
| Theorem 4.2 | The proof uses range agreement twice, first on the interpreted sentence assignment and then on the copairing of the theorem and refutation idempotents. Totality and the nonzero identity give a nonzero range. These steps establish properness of the join in the target and then in the source. |
| Corollary 4.3 | A total inverse image preserves the two equations for complementarity under the stated join hypothesis. The paragraph transferring inseparability to the restriction idempotent completion now identifies the endomorphisms of the two objects being compared. The example of a proper subobject containing every global element still applies. |
| Theorem 4.4 | The regular image of an arbitrary morphism over the sentence object is the least subobject through which it factors. A slice morphism into a theory representative exists uniquely exactly when that image lies in the theory. This proves the slice adjunction for arbitrary axiom morphisms. |
| Theorem 4.5 | Inverse translation preserves closed theories by the inequalities for logical rules. Testing a generated theory against an arbitrary closed target now gives both the translation adjunction and the equality for generation from arbitrary axioms. Functoriality of pullback and uniqueness of left adjoints between posets give the composition law. The same test gives the reflection of presentations with axioms into presentations with theories. |
| Proposition 4.6 | The comparison on derivations bounds the translated image of the conclusion by the target theory. The two constructions after the proposition now use one natural slice bijection. For a morphism $u:GX\to Y$, its transpose $u^\flat:X\to G^{\mathrm R}Y$ defines the right adjoint by pulling back along $u^\flat$. Specializing first to sentences gives the order adjunction on subobjects. Specializing to formulas gives the slice adjunction used to construct the derivation comparison from the stated rule transformation. |
| Theorem 4.7 | The proof orders the substitution equations by constructor. Substitution fixes each closed sentence assigned to a propositional atom. On an equality it substitutes in both terms. At a quantifier the equal-binder branch keeps the original quantified formula and the other branch uses the two free-variable tests. The signed-axiom bounds now precede the test for consistency of the generated theory. At the identity assignment the generated theory lies in the inverse image of a consistent theory, which proves that extraction lands in the category of pairs. Unique extension along the atom constructor then proves initiality and the adjunction. The counit statement now uses the quantified target throughout. |
| Corollary 4.8 | The ambient category supplies pullback-stable joins because joins are images of copairings. The text gives this justification at its first application of Corollary 4.3. The forward implication in 4.8 then follows by applying 4.3 along the atom constructor. In the converse the Boolean interpretation preserves values on successful substitutions. Its true sentence fiber is closed under generation, and its true and false fibers are complementary. |
| Proposition 4.9 | The proof first forms a common regular epimorphic cover $p:W\to M$ of the proposed contradiction subobject. Over $W$ the two derivations determine one list of positive labels and one valuation. Soundness gives $\mathbf t!_W=\mathbf f!_W$. Cancelling $p$ gives equality of the constant truth morphisms over $M$. Disjointness of the coproduct injections and strictness of the initial object give $M\cong0$. This argument uses the valuation only over $W$. |

## Two hypotheses tested in the review

In Theorem 4.2 the prescribed branch equations also imply $PN=0$, since $P$ and $N$ are inverse images of disjoint summand idempotents along the same partial morphism. This yields disjointness on the object of assignments. The theorem retains the semantic hypothesis expressing consistency on the whole interpreted sentence object. The proof of Proposition 4.1 retains the regular-image argument because it identifies the interpreted theorem subobject itself. [Logic review](L.md) · [Category-theory reply](C-replies.md)

In Proposition 4.6 the natural morphism $KJ_1(T)\to J_2L^{\mathrm{th}}(T)$ need not be invertible. For example, take ordinary sets, let $G$ be the identity, use the same syntax in both categories with two distinct propositional atoms, and let $\sigma$ be constant at a closed logical axiom $\tau$. For each axiom subobject, a constant map to the logical-axiom derivation of $\tau$ supplies the required conclusion comparison. Take $T$ to be the full sentence subobject. Then $KJ_1(T)$ is a constant map from a set with at least two elements, whereas $J_2L^{\mathrm{th}}(T)$ is monic. They cannot be isomorphic over the sentence object. [Logic review](L.md)

## Review record

| Reader | Frozen manuscript | Revised manuscript |
|---|---|---|
| Category theory | [Initial reading](C.md) | [Reply](C-replies.md) |
| Logic | [Initial reading](L.md) | [Reply](L-replies.md) |
| Mathematical writing | [Initial reading](E.md) | [Reply](E-replies.md) |

A fourth reader independently derived the generation identity and composition law of Theorem 4.5 from the frozen text. All three reciprocal reviews accepted the revised files. [Spot check](spot.md) · [Question draw](draw.json) · [Frozen manuscript hashes](baseline-SHA256SUMS) · [Build and galley receipt](galley-applied.json)

Two clean builds, one from the source archive, produced byte-identical 116-page PDFs. Section 4 occupies pp. 16–26. All 852 internal links resolve, and all 174 existing labels retain their numbers and pages.
