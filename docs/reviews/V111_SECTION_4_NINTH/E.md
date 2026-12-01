# Independent reader E — Section 4

The six subsections can retain their order. The chief opportunity is to show where the converse of Corollary 4.8 changes from constructing a valuation to proving that its true sentences form a theory. I found no unresolved notation or referent in the statements of 4.1–4.9.

**Scope.** Florian Lengyel, *Logical consequence and essential incompleteness in recursion categories*, version 111, commit `663e981abb227b7921b2a3ad6a657d92e652fce5`. Read both Section 4 source files and checked the rendered pages 16–26, together with the indicated definitions in §§1–3, §5.1 and Appendix A. No manuscript changes or formal verification.

| Subsection | Role |
|---|---|
| 4.1, pp. 16–17 | Defines the sentence theory by a regular image and gives the splitting and soundness interpretation in Proposition 4.1. |
| 4.2, p. 18 | Applies Theorem 3.1 to the interpreted theorem and refutation domains and transfers properness of their join to the source (Theorem 4.2). |
| 4.3, pp. 18–19 | Pulls a hypothetical separator back along the assignment (Corollary 4.3). The example of a group action distinguishes a proper subobject from a missing global element. |
| 4.4, pp. 19–21 | Constructs the generation reflection and proves the adjunction for direct and inverse image along a logical translation (Theorems 4.4–4.5). |
| 4.5, pp. 21–23 | Compares generation across ambient categories, then constructs the derivation comparison under additional hypotheses (Proposition 4.6). |
| 4.6, pp. 23–26 | Constructs the free theory on signed atoms, characterizes its essential incompleteness under consistency, and proves consistency when equality on the atom object is decidable (4.7–4.9). |

| Anchor | Reading difficulty and repair |
|---|---|
| Corollary 4.8, p. 26, `03b` 606–644 | One paragraph passes from a complementary separator through a Boolean valuation and a substitution induction to deductive closure and completeness. The reader learns what the induction proves only at its end. Begin a paragraph after the definition of \(v\). Replace “In the substitution fold … consider the pairs of an original formula and a substitution result” by “To show that the true sentences form a theory, we first prove that admissible substitution preserves the value of a formula. Use the substitution fold of Appendix A.3.” Begin another paragraph at “Hence the subobject \(K\)”. The induction is used again with a parameter in Appendix A.7 and deserves to remain. KLR §1, points 10, 12–13, printed pp. 2–3. |
| §4.6, p. 24, `03b` 405–407, optional | Once \(\theta_X:X\to S_X\) has been typed and characterized by \(j_X\theta_X=r_0\), the sentences about \(\theta_Xx\) and reindexing along \(h\) express only associativity. Delete those two sentences and pass directly to the signed axiom subobject. This economy is an editorial judgment. |

The appendix supports the early sentence-image construction (A.5), the distinction between a translation and the witnesses to preservation of substitution and rules (§4.4) matters to the uniqueness assertion in Theorem 4.7, and the two join orders in §4.1 must remain distinct. Visser §2.1 and Lemma 23, Kirst–Peters Definition 7 and Theorem 20, and Voutsadakis Definition 3 and Theorem 7 support their respective comparisons. I consulted the [original Stanford report](https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf), §1 and §§4–5.
