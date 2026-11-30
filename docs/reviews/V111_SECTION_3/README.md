# Section 3. Diagonal comparison and complementary conditionals

Three independent readers found Theorem 3.1, Corollaries 3.2 and 3.3, and Proposition 3.4 sound under the hypotheses in v111. All three recommended clarifying how Di Paola and Heller obtain the conditional in the proof of their Theorem 8.15. Section 2’s second review was complete at the [reviewed commit](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/70117336690c3af8c5bc7103975b698d0fd0e908). [Revised Section 3](../../../manuscript/latex/sections/03-sections-and-inseparability.tex) · [Second reading of Section 2](../V111_SECTION_2_REREAD/README.md)

| Passage | Revision |
|---|---|
| Opening | Identify the reversed order explicitly. The first summand inverse image under the conditional contains $F(a_1)$ and the second contains $F(a_0)$. Verify that the two summand endomorphisms of a binary restriction coproduct are restriction idempotents by composing with both injections. |
| Theorem 3.1 | Name the two inequalities to which $(Fg)^*$ is applied. Begin the range calculation with an arbitrary total $g$ for which the two inverse images vanish, as required by the universal quantifier in the conclusion. |
| Corollary 3.3 and Proposition 3.4 | Refer to $a_0,a_1$ as restriction idempotents. For a complementary pair $c,c'$, any common upper bound of $i_1c$ and $i_0c'$ is already total and has the prescribed restrictions. Their join is one such upper bound. |
| Appendix C reference | The example has a target conditional for its separator. Every target conditional with those two summand inverse images fails to lift. |
| Di Paola–Heller, §3.3 | Identify their $c^+$-dominical hypotheses. The proof of Proposition 7.7, applied to the second member of the hypothesized separator, gives a total conditional $f$ with the summand inverse images reversed. A total parameter for $f\pi_2$ gives $hg=fg$. The proof of their Theorem 8.15 finishes by preservation of joins under inverse image. The final paragraph gives the alternative argument using range agreement, as in Theorem 3.1. |

The four numbered statements in the revised LaTeX are byte-for-byte identical to those at the reviewed commit. The reading and revisions concern Section 3 and its stated dependencies. Formal verification remains under the author's hold.

[Reports, challenges and dispositions](synthesis.md) · [Independent source check](spot.md) · [Build and page comparison](galley-applied.json) · [Di Paola and Heller, pp. 615–617, 625–626](https://doi.org/10.2307/2274352)
