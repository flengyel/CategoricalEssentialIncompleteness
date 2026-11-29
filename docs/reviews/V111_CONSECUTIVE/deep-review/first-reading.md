# Independent editorial report on version 111

The Preface correctly distinguishes the 1987 and 1990 definitions of a recursion category. It separates the 1987 diagonal theorem from the incompleteness application, and the §5 opening states which direction uses a point. The Cockett–Lack footnote is correctly anchored. The selected mathematical arguments support the claims in Theorem 5.3, Proposition 8.5 and Lemma 9.3.

**Reader.** Codex (GPT-6), agent ID `/root/preface_referee`. I reconstructed the four requested answers from the manuscript before consulting Lean and without reading another reader's findings. I inspected the locally rendered Preface, the specified proofs and primary-source passages. I reviewed section organization and statements in recursive input order. The mathematical audit covers the passages identified below. I did not independently check every proof, formalization declaration, attribution, or registration.

## Reconstruction

1. **Preface, p. 4.** The callout follows the closing bracket and period of the third sentence, immediately after [12, Theorem 8.15, pp. 625–626 and 628]. This is the sentence that introduces the two inseparable domains and qualifies the category and its sections and coproducts. The note is about the meaning of “domain.” It gives Cockett and Lack’s term *restriction idempotent*, distinguished from the source of a morphism, and cites [9, p. 227]. On that page, immediately after Lemma 2.1, Cockett and Lack define a morphism fixed by restriction as a restriction idempotent. The marker, both lines of the note, and the acknowledgment appear on p. 4. [Cockett and Lack, p. 227](https://pages.cpsc.ucalgary.ca/~robin/FMCS/FMCS_06/RestrictionsI.pdf#page=5)
2. **Theorem 5.3, pp. 28–29.** For a consistent closed base theory $u:U\hookrightarrow S$, essential incompleteness of its constant family implies essential incompleteness of $u$, under the stated categorical and parameterized-deduction hypotheses. Any complete consistent closed extension of $u$ would give such an extension by constant pullback. The reverse implication is proved when this very $U$ has a total global point $1\to U$. The parameter in a slice extension may vary. Pullback along the point extracts a single complete consistent closed extension, with $E_UB_U\cong1$. A fixed logical sentence $1\to S$ factoring through $u$ supplies the point. Its factorization through *all* consistent theories suffices uniformly for the later assertions. The hypotheses alone in the first direction need neither a point nor faithfulness of the constant functor.
3. **Lemma 9.3, pp. 68–69.** For each of the two series, the omitted tail and errors in the retained distances total at most $2^{1-N}$. The signed difference divided by four consequently has error at most $2^{-N}$. With $N=k+1$ the result is strictly smaller than $2^{-k}$, also at $k=0$. Effective enumeration of the rationals gives the index of the rational approximation. Oracle specialization produces one recursive map $e\mapsto h(e)$. All oracles representing $a$ at index $h(e)$ compute the same real, with rational outputs allowed to differ. The Miller property gives $a(h(e))=r_e(a)$. The two disjoint open sets are the positive loci of the respective series. Their signs give $h^{-1}(L_a)=A_0$ and $h^{-1}(R_a)=A_1$. Off their union the value is exactly $1/2$. This uses representation-wise agreement of the represented real. Different representations need not yield identical rational codes. [Bauer and Hanson, (2.2), Definition 2.1 and Theorem 2.2](https://arxiv.org/pdf/2404.01256v3#page=7)
4. **Cockett–Guo–Hofstra, §2.1, p. 11 of the manuscript.** For a combinator $r$ on a restriction category, RR.1 asserts that $r(f)$ is a restriction idempotent, RR.2 gives $r(f)f=f$, and RR.5 takes equality $gf=hf$ to $g r(f)=h r(f)$. Their Lemma 4.12 derives RR.3 and RR.4 from those three assumptions, giving all four equations of Definition 2.12. Their §4.11 adds RR.5 to a range category for the stronger representation result. The paper's separate agreement assumption also supports the step from $PE=0$ to $P\operatorname{ran}(E)=0$ in §3. [Article, Definition 2.12 and §§4.11–4.12](https://www.researchgate.net/publication/265194097_Range_categories_I_General_theory)

## Historical framing

I checked the original articles. Di Paola and Heller, pp. 594–596, identify the algebraization of generalized incompleteness as a purpose of developing recursion theory in dominical categories. In §4, printed p. 601, their term *semigroupoid* means a category in which every pair of objects is isomorphic. Definition 4.2 adds a Turing morphism to a dominical semigroupoid. The new Preface sentence spells out this terminology accurately. Their Theorem 8.15, pp. 625–626, obtains the two diagonal domains in a category with their sections and coproducts. The proof excludes the collapse of the identity to zero. On p. 628 they connect this construction to the classical diagonal pair, and on p. 629 they explicitly reserve the algebraization for subsequent work. The Preface accurately distinguishes this theorem from the monograph’s construction of a theory. Its formulation makes no unsupported claim about subsequent publication. [Di Paola and Heller (1987)](https://doi.org/10.2307/2274352)

Heller, Proposition 5.1 on p. 1261, characterizes the dominical categories among the prodominical ones by two extra conditions: every weakly total morphism is total, and a zero product has a zero factor. In §9, pp. 1264–1265, he defines a recursion category as a prodominical isotype admitting a Turing morphism, and explicitly identifies the former dominical requirement. This verifies the direction and content of the historical change. Heller’s own opening and bibliography also record his 1985 Siena contribution. The Preface describes what the authors introduced in their joint 1987 article without assigning chronological priority over earlier discussions. [Heller (1990)](https://doi.org/10.2307/2274486)


## Numeral fiber

In §8, $[\epsilon_e,u_e]:1+E_{\ne e}\to E$ is an isomorphism since PA decides equality with the given numeral. Finite extensivity decomposes the slice of formulas as a product of the numeral slice and its complement. Every premise and conclusion retains its parameter, so the inference endofunctor decomposes too. I checked the direction of the natural isomorphism and the conjugations producing the algebra functor and its essentially surjective inverse construction. For any algebra on the numeral side, pairing it with the complement component of the transported initial algebra yields existence of the desired first-component map. Pairing any two such maps with the identity on that complement yields uniqueness. Pullback pasting over the sentence inclusion then gives the printed square, and image stability gives the generated sentence theory. The proof uses a separate decidable decomposition at each external numeral $e$. It does not require an arbitrary reindexing functor to preserve initial algebras.

## Section coverage in reading order

| Material | Editorial checks |
|---|---|
| Main, preamble, abstract, contents, Preface | Input order, claims in the abstract, terminology, note location, citation and page layout. |
| §1 | Signed generators, the diagonal comparison, associated category and the added logical-theorem hypothesis in §1.3. |
| §2 | Partial maps, restriction idempotents, range agreement, terminology for range functors, Turing morphisms. |
| §3 | Range agreement in the diagonal proof, complementary conditionals, comparison with Di Paola–Heller. |
| §4 | Interpreted theories, transfer of inseparability, generation and translation adjunctions, change of ambient category, free theories. |
| §5 | Partial slices, postcomposition, the two arguments in Theorem 5.3, and their distinct hypotheses. |
| §6 | Syntactic category, total splitting, parameterized syntax and lists, derivation objects. |
| §7 | Model interpretation, total functor, standard-code and ultrapower soundness. |
| §8 | Diagonal representation and arithmetic incompleteness, then the four nested inputs for indexed theories, independent sentences, numerical realization and numerical incompleteness, then the parent text on numeral instances and associated categories. Detailed fiber check above. |
| §9 | Binary names, oracle unanimity, weighted distance estimates, strict naming convention, signed reduction, ordered-field application, point in the slice application. |
| §10 | Fork categories, endpoint evaluation, propositional proof families, first-order extension, stated factorization of the logical point. |
| A | Syntax, sentence inclusion, substitution, finitary rules, deduction closure and regular images used in the fiber argument. |
| B | Cosheaf diagram, partial-map structure, universal object, Turing morphism and splitting. |
| C | Counterexample to dropping section lifting from the comparison. |
| D | Faithful family, numeral instances and contrast with the standard model. |
| E | Expository examples in Lean, including slice evaluation and the distinct historical registration references. |
| Bibliography | The 45 distinct cited keys all resolve. All source cross-references resolve among 165 labels. Selected source checks are identified above. |

The §5 opening now explicitly gives the implication from the constant family to the original theory and identifies a point of the theorem object as the additional datum for the converse. This resolves the editorial suggestion from the first reading. I found no mathematical error in the selected proofs. A subsequent source check located the point-free implication in `AssociatedClosedTheories.essential_incomplete_of_constant` and the pointed equivalence in `essential_incomplete_iff`. I did not replay the kernel or conduct the project-wide assertion correspondence audit.

## Edition and galley evidence

This reading concerns the working tree based on Git commit `7292de0745466f05acf928c3053649127e8ca82c`. I compared the final recursive expansion to the initial reading file byte for byte. Between the first reading and the preceding edition, the Preface opening and §5 summary changed. I then compared the complete expansion of that preceding edition with this edition. The only further changes are the explicit 1987 §4 definition in the Preface and its companion sentence with the precise 1990 citation. The Preface Git blob is `a6b38df6b0ccef884fd0e519131fb88642da7ab9`. The following SHA-256 digests identify the worktree artifacts I read. The published PDF and the active main.pdf are byte-identical. All 26 TeX sources in the worktree match the corresponding ZIP members.

| Artifact | SHA-256 |
|---|---|
| Version 111 PDF, 108 pages | `500273083fc73c8ba38ef4cc78467ba125cf02c54c67aed81fe7cf2f9b7ad73e` |
| Source ZIP | `2372f3655c01b3f1d112b3799f2fe82d7aba867a52cf871aad63f2030a4a5801` |
| Recursively expanded main.tex | `41bed3df401aecb038fde4037007e0b002cdee2c70f145cb10586fc6ab712111` |
| preface.tex | `b2a1e8a75989fb90db8ed22188230987723df459cb498e62e421572b095171b5` |
| 02-categorical-preliminaries.tex | `ff54c275ef966e7dc886dd2064bfafe37dc7b8f36042b3b46f51a811ccfcb96b` |
| 04-theory-extensions.tex | `a9b7083779c552ae13625228402f684ecfd1fa84b78d359b68767d5a3890fba8` |
| 08a-uniform-theories.tex | `e9c14f69489877544fd85612d1a295037cb24e71fd36f01a0506ef789ca3c8bf` |
| 04-miller-sequences.tex | `6694e49b9577e2b07661bb19bac57f9ab14ec4a752f6365a13cd5e86c82d93b5` |

The 108-page galley prints [12, Definition 4.2, p. 601] immediately after the 1987 definition. Heller’s citation gives Proposition 5.1 on p. 1261 and §9 on pp. 1264–1265. The entry for the Preface opens physical p. 4, the superscript resolves to the named footnote destination on that page, and its citation resolves to the Cockett–Lack entry on p. 107. I inspected a raster of the whole Preface page. The two-line note sits under the footnote rule, apart from the page number. The next page begins §1.
