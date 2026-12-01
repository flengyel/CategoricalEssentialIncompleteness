# Ninth reading of Section 4

Both Section 4 files changed. All nine numbered results hold under their stated hypotheses. This reading supplies the meet and bottom calculations behind consistency in §4.1 and gives the subalgebra used in the proof of Corollary 4.8. The initial readings used manuscript v111 at commit `663e981abb227b7921b2a3ad6a657d92e652fce5`. [Theories and interpretation](../../../manuscript/latex/sections/03a-internal-theories.tex) · [Generation, translations and free theories](../../../manuscript/latex/sections/03b-internal-adjunctions.tex)

| Subsection | Proofs and changes |
|---|---|
| 4.1. Theories and their interpretation | For a total morphism $u:W\to S$, the equation $eu=u$ characterizes factorization through the splitting of $e$. Consequently $edu=u$ characterizes factorization through the intersection of the subobjects represented by $e$ and $d$. If $0_S=mr$ splits through $Z$, then $1_Z=r0_Sm=0_Z$ and $Z$ is initial in the total category. These calculations justify the criterion for consistency before the text treats joins. Proposition 4.1 transports the range splitting and identifies its total leg as the regular image in the partial-map target. |
| 4.2. Semantic consistency and a lifted conditional | In Theorem 4.2 the interpreted assignment has nonzero range because it is total and its source identity is nonzero. Range agreement applied to the assignment and then to the copairing of the theorem and refutation idempotents proves that their join is proper. |
| 4.3. Inseparability in the source | In Corollary 4.3 the total inverse image preserves top, bottom and meets. The stated join hypothesis supplies preservation of the remaining complement equation. The example in the category of group actions shows why a proper subobject alone need not omit a global element. |
| 4.4. Generation and logical translations | Theorem 4.4 takes the regular image of an arbitrary morphism to the sentence object before generating the theory. In Theorem 4.5 the rule-instance inequalities and the sentence square show that inverse translation preserves closed theories. Testing against closed targets identifies generation on arbitrary axiom subobjects and gives the adjunction. |
| 4.5. Change of the ambient category | The text now defines the sentence-conclusion morphism for an axiom subobject in either presentation before using both morphisms in Proposition 4.6. The comparison on derivations suffices for the two generation identities. The restricted theory adjunction requires a right adjoint on the subobject orders. |
| 4.6. Free first-order theories and inseparability | The atom indexed by a generalized element is given by composition with the atom constructor. Theorem 4.7 proves extension and uniqueness, retaining both inequalities on signed axioms. Corollary 4.8 now gives the carrier of the substitution subalgebra in the parameter slice. Its proof treats failures, both quantifier branches, and the value on admissible substitutions before passing to deductive closure of the truth fiber. In Proposition 4.9, the two derivations use a single list of positive labels and a common valuation on a cover. Their opposite conclusions imply equality of the constant truth morphisms on the base by epimorphic cancellation. |

## Why the join qualification matters in §4.1

A binary relation gives a small example of the distinction between the two orders. Consider finite directed graphs with loops allowed, and graph homomorphisms given by functions on vertices that preserve adjacency. Take partial morphisms whose domains are induced subgraphs. Restriction idempotents on a graph then correspond to its induced subgraphs, ordered by inclusion.

Let $S$ have two vertices $p,q$ and exactly the edges $p\to q$ and $q\to p$. Interchanging the vertices is an automorphism. It exchanges the induced singleton subgraphs, whose meet is empty. Their join amongst induced subgraphs is $S$, since it must contain both vertices. Their join in the ordinary subobject order is the edgeless graph on both vertices: its inclusion in $S$ factors through any subobject containing both singletons. Thus the two joins can differ even for disjoint subobjects exchanged by an involution. This example concerns the subobject orders alone. [Category-theory review](C-replies.md)

## The substitution invariant in Corollary 4.8

For the valuation $v:\Phi_X\to\mathbf 2$, the kernel pair $\Phi_X\times_{\mathbf 2}\Phi_X$ is the subobject of pairs of formulas with equal values. The proof includes this subobject on successful substitution and the entire failure summand on failure. Pulling their coproduct back to the parameter $E_X=V\times\mathrm{Tm}_X$ gives the formula carrier of the subalgebra. When the substituted variable is the binder, the result is the original quantified formula, even if substitution in the body would have failed. Initiality therefore gives equality of values on the entire admissibility subobject. In Appendix A.7 the same argument is made in the slice over the list object. The comparison there is between the two truth values at the same list. [Logic review](L-replies.md)

## Independent readings

| Reader | Frozen manuscript | Revised manuscript |
|---|---|---|
| Category theory | [C](C.md) | [C’s reply](C-replies.md) |
| Logic | [L](L.md) | [L’s reply](L-replies.md) |
| Mathematical writing | [E](E.md) | [E’s reply](E-replies.md) |

The separate spot check reconstructs Proposition 4.1. In a split target the functor transports the range splitting. In the partial-map category of a regular category, the regular image of the interpreted conclusion represents that range. [Spot check](spot.md) · [Question draw](draw.json) · [Frozen manuscript hashes](baseline-SHA256SUMS)

Both clean builds, including the build from the distributed source archive, produced the same 116-page PDF. Section 4 occupies pp. 16–26. All 174 labels retain their numbers and pages, and all 852 internal links resolve. [Build and galley receipt](galley-applied.json)
