# Earlier language recommendations in the fourth review

This comparison uses the corrected v111 edition with manifest digest `b90bcbf69378078bb4a7fa0d2951cbd4fd9a1e80041a47d79d85de74ba686e09`. Page numbers refer to its 109-page PDF. These are earlier findings, checked against the current text by a reader outside the three referee seats. Recommendations below are proposals for this edition. [Previous inventory](../V111_MATHEMATICAL_LANGUAGE_THIRD/inventory.md) · [Detailed original findings and dispositions](../V111_MATHEMATICAL_LANGUAGE_SECOND/prior-index.md)

## Two proofs where an explicit operation helps

**P1. Proposition 8.8, §8.4, p. 60.** The phrase “gives a path, computing the premise and conclusion morphisms” leaves implicit which stack belongs to the recorded edge. The reference to Lemma 6.8 supplies the argument. The numerical labels in the present proof are first decoded by the bijection in lines 345–350 of `sections/08c-numerical-realization.tex`. The decoded label and the residual stack determine the edge. Replace lines 363–366 with the following, retaining the inverse construction.

```tex
As in Lemma~\ref{lem:syntactic-derivation-initiality}, process each
node after its premise derivations, in their given order. For the
decoded rule label $u\in |R_n|$, remove the premises $p_n(u)$ from
the end of the stack, record the edge $(u,s)$ with the remaining
stack $s$, and append the conclusion $q_n(u)$.
```

Here a decoded label is a member of the carrier of the numerical object $R_n$. Appendix A.1, lines 135–141, gives the edge $(u,s)$ source $s[p_n(u)]$ and target $s[q_n(u)]$, writing the premise tuple as a list. For $n=0$ nothing is removed and one conclusion is appended. This edit replaces the participle and explains what determines the next stack.

**P2. Proposition 10.2, §10.3, p. 76.** “Joins the last $n$ formula trees” does not say what is constructed from zero trees. For distinct $x,y\in V_j$, the two nullary labels give distinct trees $\theta_j(x)$ and $\theta_j(y)$ from the same stack. The forward construction already retains the atom label. Replace the sentence in `sections/09-three-point-space.tex`, lines 378–379, with

```tex
Reading the path in order, the inverse appends $\theta_j(x)$ at an
atom labeled $x$. At a negation or implication it replaces the last
one or two trees, respectively, by that constructor applied to them
in their given order.
```

Keep the following statement about relabeling and constructor preservation. Proposition 10.3 has additional proof labels and a conclusion morphism and needs its own argument.

## Remaining earlier suggestions

| Passage | Disposition in this edition |
| --- | --- |
| §9.3, Proposition 9.5, pp. 69–70, `sections/04-miller-sequences.tex`, lines 437–456 | **Already addressed.** The text distinguishes tree-to-path from path-to-tree conversion, states that a single oracle program performs the tests from every representation, and now explicitly requires a semidecision for membership in the source carrier of each conversion. That requirement gives equality of the halting domain with the source carrier for every representation. Remove W2/F8 from the list of outstanding edits. |
| Lemma B.6, B.3, p. 95, `appendices/b-three-point-cosheaves.tex`, lines 313–317 | **Optional simplification.** The two occurrences of “resulting pair” leave the regrouping implicit. An economical replacement is “Write $\pi^{-1}(y)=(p_0(y),p_1(y))$. At vertex $j$ send $v\in V_j$ to $(p_0(v),p_1(v))$, applying each $p_t$ coordinatewise. This map commutes with the coordinate projections $r_i^V$. Its inverse applies $\pi$ coordinatewise.” This gives both maps at the central and endpoint vertices, including the first coordinate retained by both transitions. |
| Appendix E.7, p. 107, `appendices/e-reading-lean-proofs.tex`, lines 261–269 | **Optional consolidation.** Introduce the displayed equivalence with “The comparison with finite Hilbert proofs preserves conclusions and inference rules and gives”, then delete the repeated “The comparison of proof objects preserves conclusions and inference rules.” The display describes a comparison specific to this calculus. Its proof requires both implications. The cited Lean source distinguishes the algebra isomorphism and its constructor equation from the membership equivalence in `theorem_mem`. Avoid describing arbitrary finite proof codes as being in bijection with each other. |
| Appendix C title, pp. 3, 98 | **Optional change of heading.** The opening sentence explicitly says the lifting hypothesis cannot be dropped from Theorem 3.1. If the heading is to state exactly the counterexample, use “Failure of the comparison theorem without section lifting”. Proposition C.1 gives a separator in the source and proves that no target conditional for the indicated complementary idempotents lifts. |
| Abstract, p. 1, and Preface, p. 4 | **Retain for this pass.** “Each such pair” in the earlier optional alternative refers to a disjoint pair generating a consistent theory. The present abstract states that hypothesis. The preface’s repeated account includes the change from dominicality to prodominicality and its relevance to Montagna’s example. In the Miller example, “one oracle program” fixes a program across different oracle computations and is mathematically appropriate. |
| §§1.5.3 and 8.1, pp. 9–10 and 51 | **Retain the local strong-separation hypothesis and its application.** The first occurrence specifies the coding and the two general implications. The second identifies the particular formula, the two diagonal sets and the lemma establishing the two numeral implications. The definability of every recursive set and strong separation of one pair are different premises. The literature term “propositional-logic-like” has its local mathematical description immediately after it. |

Two further earlier local repetitions have already been shortened. In §6.3 the remaining failure summands now share a single instruction to compose the unique morphism to $1$ with the failure injection. In §10.2 only the proposition itself now repeats the original type of $\tau$ and cites its existence; the preceding sentence defines $\tau_j$ for all three vertices. The source cases differ between this definition and the assertion about the two endpoints.

The other supplementary suggestions indexed in the second review are stylistic alternatives, including naming the pullback in the opening of §5 and naming the composite $\mathcal G_MJ_T$ at Proposition 7.2. Both constructions are specified near their uses. None of the passages assessed here requires changing a numbered mathematical statement. This comparison used the cited manuscript passages, PDF locations and, for E.7, the two cited Lean source files. There was no proof replay.
