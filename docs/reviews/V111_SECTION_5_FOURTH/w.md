# Independent writing report on Section 5

Retain the mathematics. Revise two sentences in §5.2, one to identify a morphism and the other to fix the scope of a quantifier. Neither change alters a result.

**Votes.** Mathematics requires change: no. Exposition requires change: yes, locally.

**Scope.** Florian Lengyel, *Logical consequence and essential incompleteness in recursion categories*, version 111, 29 November 2026. I read the whole of §5, checked the frozen PDF at printed pp. 26–31, and consulted the manuscript’s relevant preliminaries and definitions, including the formula and sentence closures. Baseline `ca06f83b7c0154fa9f4ab08fa0f9db74acf4407a`, manifest SHA-256 `87ac5a9ba8555bc51d6d6d67afd1181507bcf866eee11267d3b1105b3249db23`. This report judges §5. The external mathematical references were not independently verified.

## Existing outline

1. The opening and §5.1 introduce the partial-map category over a theorem object. Lemma 5.1 constructs its Turing structure, identifies the full restriction subcategory of constant objects, and recovers the slice category by splitting restriction idempotents. The last paragraph specifies the deductive system in each slice.
2. Section 5.2 constructs postcomposition and pullback for an inclusion. Theorem 5.2 proves fullness and faithfulness, the two adjunctions, failure of essential surjectivity for proper inclusions, and the sentence and theorem comparisons. The consequences for products and the numerical example distinguish the functor induced by an inclusion from transport by an isomorphism.
3. Section 5.3 defines the constant-family and evaluation functors and the partial decision morphism. Theorem 5.3 compares the essential incompleteness of a theory with that of its constant family. The proof treats a varying extension by evaluating it at a point, then relates inseparability to total extensions of the decision morphism.

## Local repairs

| Anchor | Reader difficulty and rationale | Proposed wording |
|---|---|---|
| Theorem 5.2, proof, p. 28, lines 197–200 of the section source | The apposition identifies the equation \(pm=qf\) as a morphism. Its two sides denote the same morphism. KLR §4 distinguishes mathematical expressions by their function. | “Cancelling \(i\) gives \(pm=qf\). This common composite is the unique morphism \(A\to T\) making both legs lie over \(T\).” |
| Paragraph after Theorem 5.2, p. 29, lines 265–267 | In “\(ipx=iqy\) if and only if \(px=qy\) for every …”, the trailing universal phrase initially reads as modifying only the right side. KLR §1, point 17 addresses ambiguity in left-to-right reading. | “Let \(p:X\to T\) and \(q:Y\to T\). For every pair \(x:W\to X\), \(y:W\to Y\) with common source, monicity of \(i\) gives \(ipx=iqy\) if and only if \(px=qy\).” |

## Reader checks

1. The zero span between constant families has middle object \(0\to T\) in \(\mathcal D/T\). Its composites with arbitrary spans again have initial middle object by pullback stability, and its restriction is the zero endomorphism. If the other factor has middle object \(A\to T\), the product has middle object \(0\times_T A\cong0\). Fullness puts these arrows in \(\mathscr R[T]\) whenever their endpoints are there. A middle object of a representative span need not be an object of the full subcategory.
2. For a complete consistent deductively closed extension \(W\) of \(B_Uu\), fix \(\lambda:1\to U\) and take \(W_0=s_S^*W\), where \(s_S=\langle\lambda!_S,1_S\rangle\). Then \(u\le W_0\). Pullback of \(C(W)\) gives a formula subobject closed under every original rule whose sentence part is \(W_0\). Initiality and axiom introduction give \(\operatorname{Gen}(W_0)=W_0\). Evaluation preserves the meet and bottom for consistency and the join and top for completeness. This argument accepts a genuinely varying \(W\).
3. For infinite c.e. \(A\), postcomposition with the split-category isomorphism \(r:X_A\to X\) gives the equivalence from the slice over \(X_A\) to that over \(X\), and likewise on partial-map categories. Its inverse is induced by \(e:X\to X_A\). The inclusion \(j:X_A\hookrightarrow X\) represented by \(e_A\) misses the isomorphism class of the identity family when \(A\subsetneq\mathbb N\). If \(A=\mathbb N\), the inclusion is the identity.
4. The map \(i\times1_S\) compares sentence families, and \(i\times i\) compares theorem families. Under reindexing, the former identifies \(\widetilde S_T\cong i^*\widetilde S_U\). Over that sentence object, \(i^*\widetilde u\) is \(1_T\times u:T\times U\hookrightarrow T\times S\). The map \(1_T\times i:T\times T\hookrightarrow T\times U\) witnesses \(\widetilde t\le i^*\widetilde u\). The square asserts commutativity, not equality of the two theorem subobjects.

## Definitions, types and proof placement

The prerequisites define restriction zero, restriction idempotent completion, partial-map spans, Turing morphisms, essential incompleteness, and formula versus sentence generation. Section 5 defines the partial slice before using its spans and introduces each of \(B_U\), \(E_U\), \(\delta_u\), and \(s_Z\) before an argument uses it. Section 5.3 expressly licenses the subobject/idempotent shorthand. The opening’s informal point terminology is explained in the same paragraph, a sensible instance of the latitude about definition placement in KLR §4.

The phrase “full restriction subcategory” in Lemma 5.1 is correct. Its morphisms can depend on the base parameter, even between constant objects. The split-completion display on p. 29 expressly transports \(\Sigma_i\) through the equivalences of Lemma 5.1. It makes no claim that postcomposition maps constant projections over \(T\) to constant projections over \(U\). The naturality equations use the total inclusion \(i_Y\) in one direction and its partial inverse in the other. The two incompleteness equivalences state the point hypothesis before the display. The short deductions outside formal proof environments give their arguments in place. The section requires no reorganization.

**Writing source.** Knuth, Larrabee, and Roberts, *Mathematical Writing*, Stanford report, §1 (especially points 10, 11, and 17), §4 (printed pp. 9–10, placement of definitions and exact mathematical names), and §17 (printed p. 36, Knuth’s refereeing handout on accuracy and readability). [Stanford report](https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf)
