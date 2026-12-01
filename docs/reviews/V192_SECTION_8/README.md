# Section 8

The review covered the five source files for §§8.1–8.7, including the arguments between numbered results. All ten numbered statements retain their hypotheses and conclusions. Theorem 8.3 now defines its two interpreted sets, and Corollary 8.10 verifies the point hypothesis for the original signed theory. [Section 8 before revision](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/5c06113e1e6fa96fce85c85bbae2aed5d2886d6d/manuscript/latex/sections/08-essential-incompleteness-of-arithmetic.tex) · [Revised manuscript](../../../manuscript/latex/main.pdf)

| Result | Argument checked |
| --- | --- |
| Lemma 8.1 | Finite even and odd computation traces give the required signed numeral instances in PA. Replacing the PA axioms by derivations from the presentation gives standard proof codes. The resulting universal implications transfer to every model elementarily equivalent to the standard model. |
| Lemma 8.2 | The two existential provability predicates determine a search relation. The graph inclusion and halting condition determine its values in any model in which the two truth sets are disjoint. |
| Theorem 8.3 | Soundness gives disjointness on standard codes, and the ultrapower argument transfers it. In both interpretations, the theorem set is the truth set of the chosen provability predicate, and the refutation set is its inverse image under negation. Their union is a proper subset of the interpreted sentences. The internal conclusion is incompleteness. |
| Corollary 8.4 | Pulling a recursive separator back along numeral substitution would separate the diagonal pair. In a complete consistent c.e. extension, parallel enumeration of proofs and refutations would decide membership on sentence codes. |
| Proposition 8.5 | A numeral fiber of the indexed derivation algebra has the required initiality. Stability of regular images gives the corresponding fiber of the theorem subobject. |
| Theorem 8.6 | Specializing the same program at each index gives a total sentence assignment. For each consistent presentation, a proof of either sign would make the opposite sign provable at the specialized index. |
| Proposition 8.7 | Tuple coding gives the two equivalences. Search in the c.e. graphs gives the needed sections of surjections and partial inverses of injections. |
| Proposition 8.8 | The base and step of a list algebra determine its fold by recursion. The fold preserves the parameter. Quantification deletes every occurrence of the bound variable from the body's free-variable list. The numerical and interpreted syntactic derivation codes admit inverse computable relabelings that preserve conclusions. |
| Lemma 8.9 | On the original object, splitting preserves the diagonal idempotents and their complements. Decidable equality on the atom object and disjointness of the signs give consistency by Proposition 4.9. The signed-theory criterion gives essential incompleteness. |
| Corollary 8.10 | The closed equality theorem gives a point of the original theorem object. Composition with the inclusion gives a point of each extension. The positive and negative atomic axioms give the two factorizations required by the associated-category theorem. Evaluation at the extension point gives faithfulness. |

In §§8.5–8.6, the numerical theorem idempotent of PA is the partial identity on the codes of its theorems. If the diagonal computation on $n$ has even output, PA proves $\alpha(\underline n)$. If it has odd output, PA proves $\neg\alpha(\underline n)$. Both implications persist in every c.e. extension. [Numerical incompleteness](../../../manuscript/latex/sections/08d-numerical-incompleteness.tex)

The edition records the manuscript checks and the formalization correspondence separately. [Manuscript verification](../../V192_MANUSCRIPT_VERIFICATION.json) · [Correspondence](../../../FORMALIZATION_STATUS_V192.md)
