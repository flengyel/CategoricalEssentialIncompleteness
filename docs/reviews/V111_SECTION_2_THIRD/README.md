# Section 2, Categorical preliminaries

This review covers §§2.1–2.3 of v111 at [`ae2af34`](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/ae2af34927568ad2b767b699a6e2c93b066573d0). Two declarations moved in §2.1. The proofs and the four restriction identities stand as written. [Revised Section 2](../../../manuscript/latex/sections/02-categorical-preliminaries.tex)

| Passage | Finding |
| --- | --- |
| §2.1, restriction identities | The first display used $g$ and $h$ before assigning their types. The text now introduces $f:X\rightharpoonup Y$, $g:X\rightharpoonup Z$ and $h:Y\rightharpoonup W$ before the display. The identities involving $g$ require a common source with $f$. The identity involving $h$ requires that $hf$ be defined. |
| §2.1, range agreement | Here $g$ and $h$ must be parallel. The text now gives their common type $Y\rightharpoonup Z$ before the implication. |
| §2.1, splittings | For $e=mr$ with $m$ total, $\bar r=\overline{mr}=e$. For $d=ns$ with $de=e$, $n(sm)=m$ forces $sm$ to be total. This gives the factorization required for the subobject order. In the full Karoubi envelope the restriction of $f=dfe$ is $\bar f e$. |
| §2.2, joins and sections | The restriction idempotents fixing $[a,b]$ are exactly the upper bounds of $a,b$. Precomposing the copairing with an isomorphism preserves that condition, as required in the proof that the range functor preserves joins. For partial functions, $ps=\bar s$ makes $s$ choose a preimage wherever it is defined, and $psp=p$ forces it to be defined on the entire image. |
| §2.3, zeros and Turing morphisms | For an absorbing zero $z:A\rightharpoonup B$, the first projection of $(1_A\times z)\Delta_A$ is $\bar z$. Heller’s product law therefore makes $\bar z=0_A$. In the converse direction the restriction of $f\times z$ has a zero factor. Transport of the Turing morphism along isomorphisms preserves totality of its parameters. |

The two edits preserve the splitting and section arguments clarified in the [previous review](../V111_SECTION_2_REREAD/README.md). [Build and page comparison](galley-applied.json)
