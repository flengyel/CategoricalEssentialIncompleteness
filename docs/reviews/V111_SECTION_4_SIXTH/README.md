# Sixth reading of Section 4

**Manuscript changed.** All nine numbered results hold at their stated hypotheses. The principal correction concerns the component of the rule comparison at an arbitrary object of a slice category. The other changes identify the presentation underlying an application of Corollary 4.3, give two calculations in the proofs of 4.2 and 4.9, and clarify the terminology for lists and formula translation. The initial readings used commit `7bac3acb581f94ad80756fd722261336fd1f60c5`. [Theories and interpretation](../../../manuscript/latex/sections/03a-internal-theories.tex) · [Generation, translations and free theories](../../../manuscript/latex/sections/03b-internal-adjunctions.tex)

## Changes in the manuscript

| Location | Revision |
|---|---|
| Theorem 4.2 | For $r=\operatorname{ran}(k)$ and $t'=(\widehat F\nu)^*t$, the proof derives $tr=t'r=0$ by range agreement, then applies range agreement to $[t,t']$ to obtain $r(t\vee t')=0$. This writes out the argument for $k:FU\to\widehat F S$, whose source and target can differ. |
| After Proposition 4.6 | The previous description called the premises at an arbitrary $q:B\to\Phi_1$ “premise derivations.” A label for a premise $\varphi:W\to\Phi_1$ is a morphism $b:W\to B$ satisfying $qb=\varphi$. The component $\lambda_q$ preserves the translated conclusion because it is a morphism over $\Phi_2$. The proof uses derivations when it specializes the algebra construction. |
| §4.6, before Theorem 4.7 | After the change of ambient category, the text fixes a first-order presentation before invoking essential incompleteness of $T$. The definition of a presentation supplies derivation algebras for every sentence axiom subobject. The notation for a parameterized list object is introduced at its first local occurrence. The comparison with Voutsadakis specifies recursion on formulas. |
| Proposition 4.9 | Two derivations over $Z$ determine a single list $K:Z\to\mathsf L X$. Their common assignment of truth values to atoms is the composite $\mathsf{mem}\langle\pi_X,K\pi_Z\rangle:Z\times X\to\mathbf 2$. Disjointness of $a,b$ excludes every negative label occurring in either derivation. |

## Proofs and dependencies

| Passage | What the argument requires |
|---|---|
| §4.1, Proposition 4.1 | A restriction idempotent on the chosen splitting that fixes the interpreted morphism gives a restriction idempotent on the unsplit object that fixes its image under $F$. The leastness property of the range therefore survives splitting. In the partial-map category the interpreted image mono factors through the validity mono, uniquely by monicity. Pulling back the inclusion along negation and taking the meet proves the conditional consistency assertion. |
| §4.2, Theorem 4.2 | The lifted conditional interchanges the two diagonal bounds. For the witness $k=\widehat F(\theta g)$, range agreement applies first to $k$ and then to the copairing of the two sentence idempotents. The nonzero identity of $FU$ rules out zero range. This proves properness of the join without assuming that an arbitrary inverse image preserves joins. |
| §4.3, Corollary 4.3 | Pullback along the total assignment takes a complementary separator to one on the original object. Totality enters in $\theta^*1_S=1_X$. The example $1\hookrightarrow1+G$ in $G$-sets explains why a proper join alone need not provide a global independent sentence. |
| §4.4, Theorem 4.4 | Regular image sends an arbitrary axiom morphism $a$ over $S$ to a subobject. Generation takes that image to the least closed sentence theory containing it. A morphism from $a$ to the chosen representative of $T$ in the slice exists uniquely precisely when $\operatorname{im}(a)\le T$. This gives the adjunction in the slice as well as the reflection on subobject orders. |
| §4.4, Theorem 4.5 | Pulling back the inequalities expressing closure under each logical rule includes the zero-premise logical schemes. The inclusion of the chosen nonlogical axioms follows from the separate sentence pullback. Thus inverse image preserves sentence theories, and the image–inverse-image adjunction gives the asserted identities for generation and composition. |
| §4.5, Proposition 4.6 | The regular image of $\sigma Gc_{A,S_1}$ is bounded by the image of $c_{L(A),S_2}$ by the given comparison on derivations. Applying generation gives equality of the composites on the theory orders. Restricting a right adjoint requires the additional order adjunction. The later construction by transposition assumes $G\dashv G^{\mathrm R}$ and the stated natural comparison on rules. |
| §4.6, Theorem 4.7 | Unique extension from atoms uses parameter-stable initial syntax. Closed target formulas have empty occurrence lists even when they contain binders. They are therefore fixed by admissible substitution. The evaluation extending the identity assignment has a consistent inverse-image theory containing the signed axioms. The inverse laws for assignment and extension give naturality, the counit, and the unique morphism required for comma-category initiality. |
| §4.6, Corollary 4.8 | Inseparability precludes a complete consistent extension because its theorem and refutation subobjects pull back to a separator. In the converse the Boolean valuation associated to a separator preserves the value of successful substitutions. Its true sentence fiber is deductively closed, its negation-preimage is the false fiber, and these complementary fibers give a complete consistent extension in the same presentation. |
| §4.6, Proposition 4.9 | Regular images give the two opposing derivations over a common cover of the proposed intersection. The concatenated list of the positive labels in the two derivations excludes the negative labels used by either. Soundness in the slice with the list parameter would give opposite sentences the value true on that cover. Disjointness of the two injections and descent along the regular epimorphism force the intersection to be initial. |

The example accompanying this review tests the hypothesis $L\dashv R$ in Proposition 4.6. It uses the regular functor $X\mapsto X^2$ on sets and the sentence map $(u,v)\mapsto u\Rightarrow(v\Rightarrow u)$. Every pair of derivations has a comparison with the required conclusion, since that conclusion is a logical axiom. Nevertheless $L$ fails to preserve the join of two singleton subobjects. In this example the induced functor on theories still has a right adjoint. [Calculation](adjoint-test.md)

The independent spot check reconstructed the counit of Theorem 4.7. The extension of the identity assignment on $S_P$ pulls a consistent target theory back to a consistent theory containing both families of signed axioms. In ordinary syntax the atom named by $\neg s$ and the negation of the atom named by $s$ have different outer constructors in the free language. Both evaluate to $\neg s$. [Spot check](spot.md) · [Questions and draw](draw.json) · [Baseline hashes](baseline-SHA256SUMS)

| Reader | Independent reading | Judgment on the revision |
|---|---|---|
| Category theory | [C](C.md) | [C’s reply](C-replies.md) |
| Logic | [L](L.md) | [L’s reply](L-replies.md) |
| Mathematical writing | [E](E.md) | [E’s reply](E-replies.md) |

All three readers accepted the revised Section 4. Two clean builds, one from the distributed source archive, produced identical 116-page PDFs. Section 4 occupies pp. 16–26. All 853 internal links resolved. [Build and galley receipt](galley-applied.json)
