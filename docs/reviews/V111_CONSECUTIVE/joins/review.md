# The two joins in §4.1

Let $i_X$ take a restriction idempotent on $X$ to the subobject of $X$ represented by its total splitting inclusion. Section 2.1 proves that $i_X$ embeds the restriction order into the order of all subobjects of $X$ in the total category. Its image consists of the restriction monomorphisms up to isomorphism over $X$. For $a,b$ restriction idempotents, monotonicity gives

$$
 i_X(a)\vee_{\rm Sub} i_X(b)\ \le\ i_X(a\vee_{\rm r}b).
$$

The right side is an upper bound for both terms on the left. Since $i_X(1_X)=\top$ and the embedding reflects equality, an ordinary join equal to $\top$ forces the restriction join to be $1_X$. The converse holds when every monomorphism into $X$ admits a partial inverse, since then $i_X$ is onto. The additional hypothesis appears at the beginning of §4.6. Section 4.1 assumes a partial inverse for the single theorem inclusion $m_A$.

For a total morphism $f:Y\to X$, $f$ factors through $i_X(e)$ exactly when $ef=f$. Indeed, if $e=mr$, then $rf$ is the required total factor when $ef=f$, because its composite with $m$ is total. This criterion identifies ordinary pullback with restriction inverse image, and ordinary intersection with the product of restriction idempotents. For $e=0_X$, the inclusion of its splitting is zero. The inclusion factors through any subobject by the zero morphism, which is total on the domain of that splitting. Hence $i_X(0_X)=\bot$.

Take $T=i_S(t_A)$. Its ordinary refutation subobject is $\nu^*T=i_S(\nu^*t_A)$. The ordinary consistency condition on $T$ is therefore equivalent to $t_A\nu^*t_A=0_S$. The final source conclusion of Theorem 4.2, $t_A\vee_{\rm r}\nu^*t_A\ne1_S$, implies $T\vee_{\rm Sub}\nu^*T\ne\top$. This inference needs no partial inverses for other monos. The theorem supplies incompleteness for the particular sentence theory named in its hypotheses. Essential incompleteness quantifies over all consistent closed extensions and requires the comparison hypotheses for those extensions or another argument.

## A strict inequality

Take directed simple graphs with loops permitted. Morphisms are vertex functions preserving edges. Use partial morphisms with induced subgraphs as domains. Restriction idempotents are partial identities on vertex subsets, so their joins take the induced graph on the vertex union. In the total category an ordinary subgraph can omit edges between retained vertices. Its joins take unions of vertex sets and of edge sets.

For the directed path $u\to v\to w$, take the induced subgraphs on $\{u,w\}$ and $\{v\}$. Both are edgeless. The ordinary join has all three vertices and no edges. The restriction join has all three vertices and both edges, so it is the identity. Their meets in both orders are empty. This proves strictness even for disjoint represented subobjects whose vertex union is the whole object.

This category of partial maps splits by restricting the vertex set. Its zero has empty domain and its coproduct is graph disjoint union. The range is the induced graph on the image vertices. Agreement after a partial morphism gives the same domains and values on those vertices, hence agreement on its range. In the total category, images retain the actual image edges and vertices. Maps onto both are coequalizers of their kernel pairs and stable under pullback, since a preimage of any required edge lifts its endpoints together. Finite limits are formed by imposing each edge condition componentwise, and coproducts are disjoint and stable. These are the categorical hypotheses at issue in §4.1.

To obtain the discrepancy on a sentence theory, take the terminal one-vertex looped graph for the variables, no other nonlogical symbols, and a one-element first-order structure. Give the three atomic vertices the external truth values true, false, true. Form the syntax in graphs, with edges between matching constructors induced from the edges of their inputs. Constructor recursion gives the unique algebra fold. In a parameter slice the construction retains the parameter at each node. Finite rule trees give the derivation algebra with any chosen axiom subgraph at the leaves. The induced subgraph on the true sentences is deductively closed by soundness on vertices. Taking this subgraph as axioms yields the entire true subgraph by axiom introduction. Its refutation is induced on the false sentences. The ordinary join misses the atomic edges crossing from one truth value to the other, and the restriction join contains every sentence vertex and edge. A consistent extension cannot add a false vertex since its negation already belongs to the theory. Every edge on the true vertices already belongs to the induced subgraph. Thus this theory is its only consistent extension. This is the same obstruction detected by the two-atom example in the independent review.

## Lean correspondence

The declarations below belong to `CategoricalEssentialIncompleteness.V46.RestrictionSubobjects`.

| Printed assertion | Checked declaration |
| --- | --- |
| Splitting embeds restriction domains into all subobjects | `splittingSubobject` |
| A total $f$ factors through the subobject of $e$ exactly when $ef=f$ | `splittingSubobject_factors_iff` |
| Identity, zero, meet and unary inverse image | `splittingSubobject_top`, `splittingSubobject_bot`, `splittingSubobject_inf`, `splittingSubobject_pull` |
| Equivalence of the two consistency conditions | `theory_subobject_disjoint_iff` |
| Ordinary join lies below the subobject of the restriction join | `sup_le_splittingSubobject_sup`, using Mathlib's `Monotone.le_map_sup` |
| Ordinary completeness implies restriction completeness | `restriction_sup_eq_top_of_subobject_sup_eq_top` |
| Theorem 4.2 gives ordinary incompleteness for its sentence theory | `theory_subobject_sup_ne_top` |
| Joins agree if every mono into this sentence object has a partial inverse | `splittingSubobject_sup_of_mono_inverses` |

The two examples in `V46RepresentedSubobjectOperationsChecks` apply the consistency and incompleteness conclusions in $\operatorname{Tot}(\operatorname{Split}(\mathscr R))$, using the particular inclusion `Subobject.mk m`, its partial inverse, and the ordinary pullback along total negation. The antecedent to the second example is precisely the final conjunct of `LocalConnectedness.logical_comparison`. The separate `Theorem42.lean` probe applies the production theorem directly at all its printed hypotheses, extracts that conjunct and derives ordinary incompleteness for `Subobject.mk m`.

The isolated checks used Lean 4.35.0-rc2 at `11acb17ec6b07a8f9e9173e6845197929540936b`, strict Mathlib linting and warnings as errors. The theorem module and the statement-check module compiled without diagnostics and passed `leanchecker -v`. The eleven new public declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The graph calculation above is a mathematical counterexample. The Lean checks concern the general implication and its specialization.

| Evidence | SHA-256 or result |
| --- | --- |
| `V46RepresentedSubobjectOperations.lean` | `d0b3413a9f92cb83e24902268a58f8a94918b1e1344b501f4cd1eceff1651ecb` |
| `V46RepresentedSubobjectOperationsChecks.lean` | `dcbf61758dff5308ba75b41c9cab810a9d14379a95307dd20a33f557a7c5dd7e` |
| Strict compilation, `lean.log` and `statements.log` | exit 0, zero output bytes |
| Kernel replay, `checker.log` and `statements.kernel.log` | exit 0 for both named modules |
| Direct application, `Theorem42.lean`, `theorem42.log`, `theorem42.kernel.log` | strict compilation and kernel replay returned zero |
| `Axioms.lean` and `axioms.log` | eleven dependency lists, all within the permitted axioms |
