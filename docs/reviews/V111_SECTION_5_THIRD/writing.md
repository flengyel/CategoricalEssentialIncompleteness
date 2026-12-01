# Section 5 · independent mathematical-writing report

**Minor revision.** The principal improvement is to write down the rule-closure calculation at the chosen point in Theorem 5.3. The proof already contains its ingredients. State the point hypothesis where each conclusion uses it and move the final numerical example to the result it illustrates.

**Manuscript.** Florian Lengyel, *Logical consequence and essential incompleteness in recursion categories*, Version 111, 29 November 2026. Commit `a1f77b04c3b9c91e2cc137ad3a72157832b7f6ef`, manifest SHA-256 `ddd1dbb7207e57321375672022c21fe413aa59b6db61040c27ffd364380ac8c7`. References below are to `sections/04-theory-extensions.tex` and to the printed pages of the frozen PDF.

## Existing structure

| Part | Mathematical function and dependencies |
|---|---|
| Opening, p. 26 | Associates the partial-map category of the slice over the theorem object to a theory. States the direction of transfer of essential incompleteness and describes the point used for the converse. |
| §5.1, pp. 26–28 | Identifies the completion with a category of monic-domain partial maps and defines the associated category. Lemma 5.1 (p. 27) builds the slice Turing morphism and the full recursion subcategory whose completion is the partial slice. The remark about a terminal object in the original total category distinguishes it from the completion. The final paragraph fixes the pullback syntax and constant theorem family. |
| §5.2, pp. 28–29 | Theorem 5.2 (p. 28) gives a fully faithful postcomposition functor, its two ordinary adjunctions with pullback, the result for a proper inclusion, composition and the comparison of sentence and theorem families. The proof uses spans and monicity. The following paragraph distinguishes preservation of binary products from preservation of a restriction terminal object and characterizes totality of the second unit. |
| §5.3, pp. 29–31 | Defines constant families, evaluation at a point and the partial true/false map. Theorem 5.3 (p. 30) gives the two directions of essential incompleteness under their respective hypotheses, two tests using the partial map, and an application of Corollary 4.3 to extensions of a theory. The closing numerical example (p. 31) compares two maps between isomorphic bases and uses Theorem 5.2. |

There are **three numbered results, one lemma and two theorems**. There is no numbered proposition, corollary or example in the section.

## Findings

| ID | Passage | Reader's task | Basis and repair |
|---|---|---|---|
| writing/F1 | Theorem 5.3 proof, lines 343–369, p. 30 | Verify that a fiber of a varying closed theory is deductively closed, including rules on open formulas. “Retain the parameter” and “transport preserves premises and conclusions” refer to two different square and product calculations. | KLR §1, points 11, 13, 16. Use the rule inequality already established in §4.4 and evaluate it at the chosen point. Give the fiber formula once. |
| writing/F2 | Theorem 5.3, lines 296–321, p. 30 | Decide whether the tests can be used for a particular theory when only a point of its own theorem object is known. The theorem states a hypothesis on every consistent theory, then the intervening remark weakens it. | KLR §1, points 5 and 17. Put the sufficient point hypotheses inside the respective assertions and explain how a logical theorem supplies the points. |
| writing/F3 | Definition of the partial map, lines 279–288, p. 29 | Recover its domain inclusion and its value map from “their disjoint coproduct defines this partial morphism.” These are different maps out of the same coproduct. | KLR §1, point 11. Give the representing span, keeping the order of the two Boolean values. |
| writing/F4 | Numerical example, lines 386–414, p. 31 | Recognize why this computation follows the theorem about syntactic closure. The computation uses §5.2 exclusively and contrasts postcomposition by an isomorphism with postcomposition by a proper inclusion having the same endpoints. | KLR §1, points 10 and 12. Move the entire example to the end of §5.2 and give its purpose in the first sentence. |
| writing/F5 | Theorem 5.2 proof, lines 190–196, p. 28 | Parse “in a category with pullbacks” after the statement about adjunctions on “the underlying categories.” The intended adjunctions are on the ordinary categories of partial maps; dropping the partial maps invalidates the second one. | KLR §1, point 17. Name the partial-map categories explicitly in the proof's first sentence. Optional clarification. |
| writing/F6 | First paragraph of §5.1, lines 20–29, p. 26 | Identify which leg “a monic span” requires to be monic. §2.1 already defines the convention and §5.1 later spells it out. | Independent local editing judgment. At first use say “A span … in which \(m\) is monic represents …”. No new definition is needed. |

### Local replacements and checks

**writing/F1.** A direct replacement for the transport argument uses the same point and subobjects. For every object \(Z\) put \(s_Z=\langle\lambda_U!_Z,1_Z\rangle:Z\to U\times Z\). For a closed sentence theory \(W\hookrightarrow BS\) in the slice put \(K=C(W)\hookrightarrow B\Phi\), \(W_0=s_S^*W\), and \(C_0=s_\Phi^*K\). Then \(j^*C_0=W_0\), since \((Bj)s_S=s_\Phi j\). For each rule \(p_n:R_n\to\Phi^n,\ q_n:R_n\to\Phi\), write
\[
 (Bp_n)^*(K^{\times_U n})\le (Bq_n)^*K.
\]
Pullback along \(s_{R_n}\) gives
\[
 p_n^*(C_0^n)\le q_n^*C_0,
\]
since \((Bf)s_Z=s_{Z'}f\) for \(f:Z\to Z'\) and evaluation preserves finite products. Hence \(C_0\) is closed under the original rules. As \(j^*C_0=W_0\), leastness of \(C(W_0)\) gives \(\operatorname{Gen}(W_0)=j^*C(W_0)\le W_0\), and axiom introduction gives equality. Now evaluate the inclusion, consistency and completeness as in lines 368–369. This includes nullary rules by the empty product convention. It requires no assertion that evaluation preserves initial algebras. It replaces, and so avoids repeating, the second formula for \(W_0\).

**writing/F2.** Retain the point-free implication. Introduce the displayed tests with “If \(U\) has a point, then” and introduce the last assertion with “Let \(t:T\hookrightarrow S\) be a consistent theory whose theorem object has a point.” After the assertion, add “A logical theorem that factors through every consistent theory supplies these points. For an inclusion \(i:T\hookrightarrow U\), a point of \(T\) gives a point of \(U\) by composition with \(i\).” The proof constructs the reverse direction and both tests with the single point of \(U\). The last assertion uses \(i\lambda_T\) separately for each \(u\ge t\). The published hypothesis remains a corollary for all consistent theories.

**writing/F3.** “Let \(v:V\hookrightarrow S\) represent \(\nu^*u\). Since \(u\) is consistent, the copairing \([u,v]:U+V\hookrightarrow S\) is monic. Define \(\delta_u:S\rightharpoonup\mathbf2\) by the span
\[
 S\xleftarrow{[u,v]}U+V\xrightarrow{[\mathbf t!_U,\mathbf f!_V]}\mathbf2.
\]
Its restriction represents \(u\vee\nu^*u\).” The two cross pullbacks are initial by consistency, and pullback-stable disjoint coproducts give the monic copairing. The convention \(\mathbf2=1+1\) and the order of its named injections were given on p. 25. Keep the codomain of the constant-family map \(U\times\mathbf2\) in the next display.

**writing/F4.** Suggested opening after relocation: “Even when two bases are isomorphic, postcomposition with a proper inclusion between them can miss the identity family.” Retain the construction of \(r:X_A\to X\), then specify that it induces an isomorphism of the slices of \(\operatorname{Tot}(\operatorname{Split}(\mathrm{Rec}))\). The given proof of the failure for \(j:X_A\hookrightarrow X\) uses only the properness of this particular map. The general theory's syntax hypotheses are unnecessary for this application of the proof.

**writing/F5.** “For any category \(\mathcal E\) with pullbacks and any monomorphism \(i:T\hookrightarrow U\), the two adjunctions hold between \(\operatorname{Par}(\mathcal E/T,\mathrm{Mono})\) and \(\operatorname{Par}(\mathcal E/U,\mathrm{Mono})\).” The context of the original statement does identify these categories. The distinction matters even in sets: for the proper inclusion of a singleton in a two-element set, the identity of \(T\) gives a total map \(i^*(1_U)\to1_T\), while no total map \(1_U\to i\) over \(U\) exists. In the partial-map category the needed arrow is defined precisely on \(T\).

### Definition order and proposed deletions tested

Restriction, totality, the order on partial maps, inseparability, splitting and partial-map spans are fixed in §2.1. The definitions of a recursion category, a Turing morphism, the parameter and a restriction terminal object occur in §2.3. §4.1 defines consistency, completeness and essential incompleteness; §4.4 defines \(C(A)\) and \(\operatorname{Gen}(A)\). The opening of §5.1 supplies \(m^\dagger\); lines 40–48 define \(\mathscr C[T]\). The lemma introduces \(Q,\tau,\mathscr R[T]\) before its proof. \(\widetilde S_T,\widetilde t\) precede Theorem 5.2. The functors \(B_U,E_U\) and the arrow \(\widetilde\delta_u\) precede Theorem 5.3. The choice of point for \(E_U\) is actually stated. No glossary or wholesale renaming is justified.

Retain the distinction between adjunctions on the underlying categories and the partial unit, and between the original total category and the total category of the completion. The repeated graph embedding in Lemma 5.1 serves a new purpose at lines 114–120: its splitting exhibits every slice object in the completion. If compressed, keep its splitting equations. Likewise \(Bv\) and a varying extension \(W\) require different arguments. Deleting the latter argument as repetitive would leave part of Theorem 5.3 unproved.

## Four factual checks

1. Given a span between images of \(p:X\to T\) and \(q:Y\to T\), commutation over \(U\) says \(ipm=iqf\). Cancelling the mono \(i\) gives \(pm=qf\). The same span and middle-object isomorphisms therefore work over \(T\).
2. The square pulling back \(U\times X\to U\) at \(\lambda_U:1\to U\) has fiber canonically isomorphic to \(X\), by the projection to \(X\); its map into the family is \(s_X\). This is natural on both legs of every constant span. Thus \(E_UB_U\cong1\), which need not be a literal equality for chosen pullbacks.
3. Represent a partial morphism \((X,e)\times Q\rightharpoonup Q\) by \(f\) with \(f(e\times1_Q)=f\). Choose a total parameter \(a:X\to Q\) in the original category. Then \(f=\tau((ae)\times1_Q)\) and \(\overline{ae}=e\), the identity of \((X,e)\). Thus \(ae\) is total on the split object.
4. If \(i\) is a proper monomorphism, \(1_U\) is outside the essential image. An isomorphism from \(1_U\) to \(ip\) would be total, giving a section \(pb\) of \(i\); monicity then makes \(i\) invertible. If \(i\) is invertible, \(1_U\) is in the image up to isomorphism.

## Editorial source and scope

I independently read the Stanford report by Donald E. Knuth, Tracy Larrabee and Paul M. Roberts, *Mathematical Writing*. In §1, printed pp. 2–3, points 5, 10–13, 16 and 17 concern self-contained statements, connected exposition, complementary formulations, reader motivation, the prose surrounding formulas, displayed formulas and unambiguous reading order. In §4, printed p. 9, Larrabee reports Knuth's qualification that delaying part of a definition can help and its placement requires judgment. This supports keeping the introductory preview and defining the functors at their use. The two rule inequalities, the Boolean span and the relocation of the example are my applications. [Stanford report](https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf)

I read all of Section 5 in the supplied LaTeX, checked its six rendered pages against the PDF, and checked the cited prerequisite definitions and Corollary 4.3. This filing is a writing review. It does not assess the entire manuscript, priority, external mathematical references or formalizations. The frozen source was not edited.
