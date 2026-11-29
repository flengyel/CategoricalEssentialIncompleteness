# Review of the additions to v111

**Minor revision.** The written proof of Lemma 6.8 needs one mathematical correction. All three reviewers retain the statements of Lemma 6.8 and Theorems 4.7 and 5.3. The two mathematical reviewers reconstructed both directions of the list criterion in Appendix A.1 in arbitrary parameter slices. [Reviewed edition](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/67dd15b55c2955dc6f2055b501079965f439e222)

## The correction to Lemma 6.8

In §6.4, p. 41, the sentence following equation (8) identifies its right-hand side with the specified inference summand. The premise program $u_n$ returns the ordered conclusions in the chosen product, which Appendix A.1 associates to the left. Equation (8) supplies the right-associated numerical tuple to the graph of that program. Equation (8) can describe the coded predicate by definition even when that predicate gives the wrong inference summand. [Proof, including equation (8)](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/67dd15b55c2955dc6f2055b501079965f439e222/manuscript/latex/sections/05a-internal-syntax.tex#L620-L675)

Take the numerical judgment object, nullary axioms concluding 0 and 1, and a ternary rule with ordered premises $(0,0,1)$. With the manuscript's pairing $p(a,b)=2^a(2b+1)-1$, one obtains $p(p(0,0),1)=2$ and $p(0,p(0,1))=4$. The three leaf derivations satisfy the specified rule. The numerical test rejects their root. Arity three is the first discrepancy. The Hilbert rules used in the applications have arities zero, one and two.

**Recommended repair preserving the tree codes.** At §6.4 lines 624–630, define the right-associated tuple code before choosing the premise index. For each $n$, let $\rho_n$ decode a left-associated tuple and re-encode its entries in the same order using the right-associated code. Choose $u_n$ for $\rho_n (i^{-1})^n p_n j_n$, with $v_n$ as before. At arities zero and one use the identity on the chosen presentations. The pairing projections give primitive-recursive programs for $\rho_n$ and its inverse for each fixed $n$, and PA proves their inverse equations on the chosen carriers. This retains (8), the numerical node constructor, and the reductions that use those codes. The parent revision explicitly chose the right-coded predicate presentation before selecting the index. The shortened proof dropped that specification. [Parent proof](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/0dd6ee0bab9aace0daa1757c81b59d945c464de7/manuscript/latex/sections/05a-internal-syntax.tex#L679-L690)

Lean proves initiality with left-packed argument tuples and stores trees as postfix words. The existing constructor square concerns that representation. The source comparison located no formal assertion that the conflicting numerical codes agree. [Lean comparison](lean-coding.md)

## Other findings

| Passage | Finding | Disposition |
| --- | --- | --- |
| Appendix A.1, pp. 82–83 | Maietti states Propositions 7.3 and 7.5 for list-arithmetic pretoposes and explicitly says on p. 70 that regular locoi suffice for the constructions. | Cite p. 70 alongside the proposition numbers. Proposition 2.7 supplies the separate slice and reindexing assertion. [Published paper](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/TAC/volumes/24/3/24-03.pdf) |
| Appendix A.1, uniqueness | The expansion fold processes a forest from left to right. Its accumulator is a path from the empty stack to the current stack. | Name this object and its update. If the current path ends at the stack $s$, follow it by the next child path with $s$ prefixed to every vertex and edge. Contracting the last children appends their rule edge to the expansion. The proof requires no equality test on the object of judgments. |
| Proposition 10.2, §10.3 | The chosen carrier for $1+X^\#$ uses a separate tag for the empty list, while §8.4 uses numerical sequence codes. | Say the component carriers are computably isomorphic. Send the empty tag to the empty sequence and send a nonempty-list code to the sequence of its encoded entries. Decoding gives the inverse, and entrywise relabeling commutes with this map. |
| Appendix A.1, proof order | The source–target pullback defining $T$ appears after the first use of its fibers. | Optional. Move the existing pullback description to the introduction of $T$. |
| §1.4 and Table 1, Lemma 8.9, §§9–10, Appendix D.1–D.2 | The roadmap distinguishes the free theories, the ordered-field example and the two levels of the cosheaf example. Lemma 8.9 uses decidable equality and PA-provable disjointness. Appendix D distinguishes failure to reflect disjointness from failure to reflect separability. | Retain these passages. The writing reviewer checked the destinations of the 13 links inside Table 1. |

## Review record

All three are author-side AI filings. Mathematical referee 2 and the writing referee found the tuple discrepancy independently. Mathematical referee 1 confirmed the witness on exchange. The initial claim that the same defect was present in the parent was withdrawn after examining its explicit presentation choice. The two mathematical referees verified the regular-locos hypothesis against the published article. [Assignments](assignment.md) · [Snapshot manifest](SHA256SUMS) · [Blind factual check](spot.md)

| Reviewer | Initial filing | Cross-review | Dispositions | Replies |
| --- | --- | --- | --- | --- |
| Categorical referee | [Initial](mathematical-1.md) | [Challenges](mathematical-1-challenges.md) | [Dispositions](mathematical-1-dispositions.md) | [Replies](mathematical-1-replies.md) |
| Arithmetic and applications referee | [Initial](mathematical-2.md) | [Challenges](mathematical-2-challenges.md) | [Dispositions](mathematical-2-dispositions.md) | [Replies](mathematical-2-replies.md) |
| Mathematical writing referee | [Initial](writing-1.md) | [Challenges](writing-1-challenges.md) | [Dispositions](writing-1-dispositions.md) | [Replies](writing-1-replies.md) |

The scope was the additions and the proofs that use them, including the two arithmetic examples in Appendix D. The vote on changing a general result's statement was 0 in favor, 3 against. The panel's recommendation is a local revision to the proof. All challenges received a disposition and a reply. All three seats participated in every assigned stage, with no outstanding dissent or participation deductions. The report records findings on the pinned manuscript. No new Lean or Comparator replay was performed. The two general implications in Appendix A.1 and finite truth-table soundness for Proposition 4.9 remain open in Lean.

## Disposition in corrected v111

Lemma 6.8 now chooses the premise index after converting to the right-associated tuple of equation (8). For the review’s ternary rule this sends the left code 2 to the tested code 4. Two readers independently checked the repaired argument. Appendix A.1 cites Maietti’s remark on p. 70, introduces the source-target pullback before using it, and specifies the accumulator and update in the uniqueness proof. Proposition 10.2 gives the component coding isomorphism, its computable inverse and its compatibility with transitions. The mathematical corrections were checked in the manuscript. Lean remains on hold by instruction of the author. [Corrected galley](corrected-galley.json) · [Formalization status](../../../FORMALIZATION_STATUS_V111.md)
