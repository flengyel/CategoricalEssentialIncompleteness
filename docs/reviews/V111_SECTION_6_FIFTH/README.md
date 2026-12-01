# Section 6, fifth reading

All nine numbered results hold under their stated hypotheses. The main proof revision supplies a witness in the construction of equalizers in Lemma 6.3. The arithmetic application after Theorem 6.9 also needed to specify the variable object and the choice of axiom sentences. This review covers Section 6 on pp. 31–45, including the construction of the syntactic category before Lemma 6.2. [Starting revision](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/19563c89bb875b4f11f354296bc129912ea47717) · [Revised manuscript](../../../manuscript/latex/main.pdf)

## Lemma 6.3

For parallel morphisms $\Gamma,\Delta:C\to D$, the proposed equalizer consists of those $x$ in $C$ for which $\Gamma(x,y)$ and $\Delta(x,y)$ hold for some common $y$. Suppose $\Gamma\Lambda=\Delta\Lambda$ and $\Lambda(a,x)$. Support gives $C(x)$ and totality gives $y$ with $\Gamma(x,y)$. Equality of the composites supplies $x'$ with $\Lambda(a,x')\land\Delta(x',y)$. Functionality of $\Lambda$ gives $x'=x$. The same graph defines the factorization through the equalizer, and the inclusion is monic. The use of totality matters. If both parallel relations on a singleton are empty, composing with the identity makes their composites equal, yet there is no common output. [Predicate category and proof](../../../manuscript/latex/sections/05a-internal-syntax.tex)

For a provably surjective morphism $\varepsilon:C\to D$, the search returns one preimage for each $y$ in $D$. Its program graph $G_s(y,x)$ is PA-provably functional and implies $\varepsilon(x,y)$. Surjectivity in $T$ gives the search its full domain $D$. For example, both elements of a two-element predicate map to a singleton. The converse relation has two outputs at that singleton, and the search still defines a section. In the subsequent construction for a monomorphism, injectivity proved from the kernel pair makes the entire converse relation functional. [Predicate and categorical checks](model.md) · [Lean equalizer construction](../../../Lean/CategoricalEssentialIncompleteness/V46SyntacticPredicatesLimits.lean#L350-L369) · [Lean selection and section equation](../../../Lean/CategoricalEssentialIncompleteness/V46SyntacticPredicatesImages.lean#L123-L190)

## Coverage

| Result | Proof or application examined |
|---|---|
| Lemma 6.1 | Least successful stage, program output, and the distinct pairings used for product coordinates and program specialization. The text now identifies $y$ as the output of the halting computation. The stage test returns $y+1$. |
| Lemma 6.2 | The search on a $\Sigma_1$ relation has its existential domain. A proof of functionality in $T$ then identifies each search output with the unique relation value. |
| Lemma 6.3 | Predicate equivalence, finite limits, regular images, disjoint and stable finite sums, sections and partial inverses. The text types the graphs used in composition and uses the notation $m^\dagger$ from Section 5 for a partial inverse. |
| Lemma 6.4 | Induction in PA collects a list of witnesses, including at nonstandard lengths. With no disjuncts, only the empty input list qualifies. |
| Proposition 6.5 | The last record determines the ordered arguments of a parsed word. The text specifies the lengths of constructor records and distinguishes a record from a word of record codes. |
| Proposition 6.6 | Over a parameter $p$, induction starts at nil in the fiber and uses cons in that fiber. The graph requires both the parameter predicate and the list predicate. |
| Proposition 6.7 | The test for capture at a quantifier, substitution on its admissible inputs, and the complement of admissibility inside the supported source. |
| Lemma 6.8 | Both directions of the equivalence for the tree predicate, the order of premises, and the tree–path comparison. With no nullary rules, empty premise tuples alone cannot yield a derivation. |
| Theorem 6.9 | The sentence-conclusion image and its leastness. The modus ponens table distinguishes its product projections from numerical pairing projections. The arithmetic application fixes $V=(\omega,1_\omega)$ and a c.e. set of axiom sentences in the chosen coding. |

The unnumbered arguments checked include composition on the quotient, range agreement, restriction products, coproducts, the Turing morphism and the partial-map representation. The opening now attributes the syntactic category $S$ to Montagna using his notation on p. 105. The section uses the paper’s convention for a recursion category. [Independent proof tests](adversary.md) · [Syntax and derivations](syntax.md) · [Terminology and notation](language.md) · [Montagna, pp. 105–108](https://doi.org/10.1305/ndjfl/1093634998)

Four readers filed reports on the frozen inputs before the question on nullary rules was drawn. Two readers checked the revised sources. Two clean builds, one from the source archive, produced identical 115-page PDFs. All 27 archive members match the working sources. [Frozen inputs](SHA256SUMS) · [Draw and report digests](draw.json) · [Nullary rule check](spot.md) · [Final mathematical reading](final-math.md) · [Final writing reading](final-writing.md) · [Build and galley](galley-applied.json)

The Lean comparison was by source inspection. The entries for Lemma 6.3, Theorem 6.9 and Lemma 7.2 now identify the open comparison between the printed Kleene numbering and Lean’s program numbering. The correspondence also records the outstanding comparison between the two derivation-tree codings in Lemma 6.8. Lean, Comparator and Palomar were not run for this edition. [Formalization correspondence](../../../FORMALIZATION_STATUS_V111.md#section-6)
