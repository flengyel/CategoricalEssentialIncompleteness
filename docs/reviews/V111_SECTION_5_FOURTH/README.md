# Fourth review of Section 5

**Manuscript changed.** The revised Section 5 makes explicit how a span over the theorem object represents a partial morphism, and how the completion argument in Lemma 5.1 uses this description. Two sentences about monicity in §5.2 have been revised. All three numbered results hold under their published hypotheses. The mathematical statements, the numerical example and the proof of Theorem 5.3 are retained. [Section 5 source](../../../manuscript/latex/sections/04-theory-extensions.tex) · [Manuscript PDF, p. 26](../../../manuscript/latex/main.pdf#page=26)

## Findings and changes

| Passage | Finding and disposition |
|---|---|
| Opening, p. 26 | The functorial construction applies to every theory. The cited incompleteness theorem assumes a consistent theory. The opening now places consistency at the invocation of Theorem 5.3. |
| §5.1, partial maps of a slice | Lemma 5.1 composes a partial morphism over $T$ with the ambient projection $\pi_2$. The section now establishes the identification at its first use. For a span with legs $m,f$, the morphism $h=fm^\dagger$ satisfies $qh=p\bar h$. Conversely, splitting $\bar h=mm^\dagger$ gives $qhm=pm$, so the span with legs $m,hm$ lies over $T$. |
| Lemma 5.1, p. 27 | The two spans with legs $(1_A,m)$ and $(m,1_A)$ split the idempotent represented by $(m,m)$ through $pm:A\to T$. An isomorphism $k:X\to Q$ gives the total morphism $ke:(X,e)\to Q$ and its left inverse $ek^{-1}$. These witnesses replace the undefined phrase “total embedding.” |
| Lemma 5.1, completion | Full faithfulness follows from the description $h=dhe$ of morphisms between splittings and the fullness of the constant-family subcategory. Essential surjectivity follows because the graph of $p:X\to T$, together with its partial inverse, splits a restriction idempotent on the constant $Q$-family through $p$. The proof now gives the two arguments separately. |
| Theorem 5.2, p. 28, and its product consequence | The common composite of $pm=qf$ is the morphism from the middle object of the span to $T$. In the product argument, the common source $W$ and the two morphisms $x,y$ are now quantified before $ipx=iqy\iff px=qy$. |
| Theorem 5.3, p. 30 | For a varying closed theory $W$, the fiber at a point is closed under each rule, including the rules of arity zero. The forward implication requires no point. A point of $U$ suffices for the converse and both Boolean tests, and a point of $T$ supplies the points of the extensions in the reduction. The restrictions and comparison isomorphism already give reflection of total extensions. |

## Scope and independent checks

The readers also verified composition of monic spans, the restriction-terminal equation, the parameter on a split object and in the partial slice, product with a zero morphism, collapse if the original total category has a terminal object, both adjunctions on partial morphisms, exclusion of the identity family by a proper monomorphism, the comparison of theorem subobjects, and the numerical example. The spot check distinguished the isomorphism induced by inverse enumeration from the proper inclusion between the same numerical objects. [Spot check](spot.md) · [Draw and initial report hashes](draw.json)

The initial readings used the 28 manuscript files at commit `ca06f83b7c0154fa9f4ab08fa0f9db74acf4407a`. The selected question was drawn uniformly after the three initial reports were filed. M and R found no need for a substantive change. W identified the two local §5.2 ambiguities. In the exchange all three accepted the local corrections. All three read and accepted the final source with SHA-256 `2228431e0ca8671f1eff6644c2e808fd97489cacfd60ef616247f21cb7455dab`. [Baseline source hashes](baseline-SHA256SUMS)

| Reader | Initial reading | Peer review | Revised text |
|---|---|---|---|
| M, category theory | [Reconstruction](m.md) | [Response](m-replies.md) | [Final judgment](m-final.md) |
| R, categorical logic | [Reconstruction](r.md) | [Response](r-replies.md) | [Final judgment](r-final.md) |
| W, mathematical exposition | [Reading](w.md) | [Response](w-replies.md) | [Final judgment](w-final.md) |

Two independent builds, one from the distributed ZIP, produced the same 116-page PDF. Section 5 occupies pp. 26–31. All 27 archive members matched the manuscript source, and all 851 internal PDF links resolved. [Build and galley receipt](galley-applied.json)
