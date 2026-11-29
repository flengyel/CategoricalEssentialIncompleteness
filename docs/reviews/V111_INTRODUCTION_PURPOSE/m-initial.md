# M • Independent mathematical reader • Initial filing

**Yes. Accept the introduction as submitted.** Section 1 lets a research reader reconstruct the obstruction, distinguish the free theory from a theory receiving its generators, and find the theorems proving each assertion. My one suggested addition would help readers select a proof route.

**Question and version.** Does the introduction as printed adequately serve the research-monograph audience of Florian Lengyel’s *Logical consequence and essential incompleteness in recursion categories*? Version 111, commit `620f314a7131f47d2de532f42d83b7c46f9eae31`, manifest SHA-256 `6ed8a17aedcc9da8879c50115e7696521e48ae85b4a16379f87a1b8a219fab33`. I read §1 in sequence before the abstract, preface and contents, then reread the printed passages against the body, particularly §§3.1–3.2, 4.2–4.6, 5, 8–10 and A.1. This is an independent AI author-side assessment.

### (A) Hard blockers

None established.

### (B) Major weaknesses

None established. **M/F1.** In the opening and §1.1 (p. 5), the reader gets both halves of a precise answer. A complete consistent extension supplies complementary theorem and refutation subobjects. Pullback along the atom constructor therefore separates the signed indices. Conversely, a complementary pair on the indices supplies a two-valued interpretation of the atoms on a one-element domain, whose true sentences give an internal completion. Corollary 4.8 (pp. 24–25) requires consistency and fixes the language. Proposition 4.9 supplies consistency from disjointness when equality on the atom object is decidable. The separate standing assumption concerns decidable equality of variables. Retain the opening enumeration and the one-element converse. Removing either would make the relation between a separator and a completion harder to recover on a first reading.

The text’s contribution is visible beyond the criterion. Theorem 4.7 identifies the generated theory with its atom assignment as initial among consistent target theories equipped with an assignment satisfying the signed bounds. Theorem 4.7's hom-set bijection is natural because both composites extend the same assignment on atoms. The abstract and preface (pp. 1, 4) explain why starting from a recursion category addresses Di Paola and Heller’s project. Sections 1.5.2–1.5.4 distinguish their diagonal theorem, Smullyan’s inverse-image argument and the numerical comparison with the Janiczak construction from the first-order universal property. The priority statement on p. 10 is explicitly qualified.

### (C) Minor issues

**M/F2.** Page 6, §1.2, from “Where do inseparable pairs come from?” to Theorem 4.2. On a first reading I could follow the hypotheses of the comparison theorem, but could not yet tell which examples need the lift into the source. The closing sentences of §4.3 (p. 18) supply precisely that information. An optional sentence after Theorem 4.2 would suffice. “Section 8 uses this comparison for the syntactic arithmetic theory. The numerical, Miller-sequence and cosheaf arguments use the pullback criterion of Corollary 4.3.” This describes the passage from a pair to incompleteness, leaving room for diagonal arguments used earlier to produce a pair. The cost is one repeated pointer. Replacing the lift statement itself would lose an important restriction, witnessed by Appendix C. Local ambiguity of emphasis, structural evidence, easily repairable.

### (D) Cross-section consistency

**M/F3.** The examples fit their claims. Theorem 8.3 concerns the arithmetic theory and its standard and ultrapower interpretations. The free theory on nullary predicates in Lemma 8.9 is a different theory and assumes consistency of PA. Theorem 9.7 concerns same-language consistent extensions of the ordered-field theory with uniformly semidecidable axioms. Corollary 10.6 gives the c.e. extension result at each endpoint. Proposition 10.8 establishes the internal conservative first-order extension. Section 1.3 (p. 6) also gets the direction of Theorem 5.3 right. Constant families transport completions to the slice. A point lets one evaluate a parameter-dependent completion back in the base. Keep this qualification.

### Four controls

1. Effective coding recognizes the two sentence forms. Enumerate theorems of the proposed same-language extension until one sign of the given atom appears. Completeness guarantees termination, consistency excludes competing answers, and extension of the signed axioms forces inclusion of A and exclusion of B. Hence the positive answers form a recursive separator (§1, p. 5).
2. For the free source with only the X-indexed nullary predicates, every total assignment into the target **sentence** object extends uniquely as a logical translation, under the common-variable and syntax hypotheses. Fix variables, send each atom to its assigned closed formula and extend through the logical constructors. For the specified consistent theories it is a theory morphism precisely when the assignment sends a into theorems and b into refutations. The inequalities constrain theorem preservation, not syntax extension (§1.1, p. 5 and Theorem 4.7, pp. 23–24).
3. For a representation p, one fixed program reading the first binary digit decides a separator C_p. The answers at indices with value 1/2 may depend on the representation. There is no single program deciding one and the same separating set for every p (Corollary 9.4, p. 67).
4. The prose immediately above Table 1 (p. 7) directs readers to §9.3 (p. 68) for ordered fields with constants and §§10.3–10.4 (pp. 74, 78) for the two cosheaf signatures. Section 1.1 links to Appendix A.1, “Initial algebras from parameterized lists” (pp. 81–82), for the general passage from lists through finite rule trees to syntax and derivations stable under change of parameter.

### (E) Acceptance conditions

None. Retain the display of the two signed bounds, the comparison hypothesis and the examples’ distinct effective qualifications. The optional pointer in M/F2 is no condition of acceptance.

### (F) Limits and source

I used Knuth, Larrabee and Roberts, *Mathematical Writing*, §1, items 10–13 and 24 (printed pp. 2–5), on keeping the argument visible through notation and motivating the opening. Leslie Lamport’s discussion of the value of a concrete example in §31 (p. 70) explicitly concerns papers. Here the first paragraph earns its place in a monograph because its algorithm reappears as the pullback of a separator. I also consulted §§15–17 on the distinction between a reader’s difficulty and a mathematical error. [Stanford report](https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf)

No blocker or unresolved question determines the verdict. I did not audit all proofs, the Lean project, or historical priority. The recommendation concerns the printed introduction and is independent of those unexamined matters.
