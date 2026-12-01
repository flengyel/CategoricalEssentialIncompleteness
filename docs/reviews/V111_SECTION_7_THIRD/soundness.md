# Independent mathematical reading of §7.3

Lemma 7.5 and Proposition 7.6 follow for the printed calculus. The binder clauses prevent capture, and the proof predicate interpreted in the standard natural numbers supplies externally finite trees. No mathematical repair is required in these two results.

**Record.** Florian Lengyel, *Logical consequence and essential incompleteness in recursion categories*, version 111, 29 November 2026, frozen commit b1a9ad1c0bd036f74f617503a8c3df4dcf99a361. The SHA-256 of the supplied manifest is a135f204d27a404207842fc934389bf74d294f6d252104e9a594905ca8658623. Its files verified. Printed pp. 46–48 and TeX sections/06-interpretation-in-models.tex:187–365. This reading precedes comparison with any prior review, peer's findings or Lean. No source modification.

## Order and dependencies

The first two sections of the argument set up (i) the standard codes, their syntactic negation and the chosen c.e. axiom presentation, and (ii) the external set of codes of sentences true in a separate arithmetic-language structure K. After the definition of the concrete admissibility map, Lemma 7.5 establishes truth under substitution. Proposition 7.6 then proves a closed sentence at the root of any standard proof tree true in K and corestricts the conclusion function. Section 7.4 transports this factorization. Theorem 8.3 obtains K from consistency by external first-order completeness, uses 7.6 for the standard case, and 7.9 for the ultrapower.

The finite word parser and unique ordered decomposition are in §6.2. Proposition 6.7, especially sections/05a-internal-syntax.tex:547–605, implements free variables and the free-for substitution test. Lemma 6.8 (lines 637–686) encodes rule labels, premise positions and node conclusions, with each child code strictly less than its parent. Theorem 6.9 (lines 761–765, 783–808) chooses the formula presentation to be the identity and restricts the root to sentence codes. Appendix A.3 proves the absent-variable equation, including the case of a child failure masked by a binder of the replacement variable. Appendix A.5 (printed pp. 92–93, equations (26)–(32)) gives the literal schemes and parameter objects. Proposition 7.4 preserves the finite-limit and coproduct constructions involved. This is enough to identify the standard instances of every scheme. It does not require that an arbitrary finite-limit-preserving functor preserve initial algebras.

## Reconstruction

For any finite term, or formula, evaluation in K is invariant under changes outside its free occurrences. Structural induction establishes this, with the quantifier step modifying two assignments at the same name to the same value. The resulting assignments agree on all free variables of the body. For a term r, variable substitution is an assignment update at x and function symbols commute with evaluation of the substituted arguments. This proves the term equality, including constants. The same equality handles both relation instances and equality atoms. Negation and implication preserve the equivalence by their truth clauses.

At the quantifier ∀y ψ put a = ⟦t⟧σ and proceed as follows.

1. If y = x, the algorithm outputs the original quantified formula regardless of the recursive result on the body. For every b the second update at x overrides the first. No invariance of t with respect to y is used.
2. If y ≠ x and x is absent from FV(ψ), Proposition 6.7 gives that substitution leaves ψ unchanged. Changing x leaves the truth of the whole formula unchanged. The term may contain y in this case as well.
3. If y ≠ x and x is free in ψ, success at the parent implies success at the body and y absent from FV(t). For every b, ⟦t⟧ at σ[y↦b] equals a, so the induction hypothesis at this assignment gives truth of ψ at σ[y↦b][x↦a]. Distinct updates commute, giving σ[x↦a][y↦b]. Quantify over b. A term containing y in this branch is inadmissible. For example, blindly substituting y for x in ∀y(x=y) over ℕ yields ∀y(y=y), while ∀y(x=y) is false under the updated assignment.

The two code assertions use Proposition 6.7, interpreted in ℕ. The graph of the term algorithm returns the term code, and the graph restricted to its successful branch returns the substituted formula code. The product comparison followed by the stated identification of variables makes sense of the unencoded input triple. A monomorphism interpreted by a finite-limit-preserving functor gives the asserted unique preimage in its image.

For the derivation induction the correct invariant is truth at every assignment into |K|, allowing open intermediate formulas. The three propositional schemes (26)–(28) are tautologies. For (26), if φ holds, ψ→φ holds. For (27), if the two antecedent implications and φ hold, one obtains ψ and then χ. For (28), failure of φ→ψ would give φ and ¬ψ, contradicting the antecedent. For (29), specialize universal truth at the value of t and apply Lemma 7.5 to the admissible triple. In (30), x absent from FV(φ) carries truth of φ to every σ[x↦b], where the quantified implication supplies ψ. For (31), the interpretations of the two occurrences of t are equal. For (32), u=t makes the x-updates by their values identical, so the two applications of Lemma 7.5 give equivalent truths. Each required admissibility condition occurs in the rule's parameter object.

Every nonlogical leaf is a sentence of Γ true in K. The two children of modus ponens occur in the order φ and φ→ψ, and truth at a fixed assignment gives ψ there. Generalization uses the premise at every modified assignment σ[x↦b]. No open, undischarged nonlogical assumption is being generalized. In ℕ every code satisfying Prf_A expands to a finite labelled tree, with rule conclusions matched to the ordered child conclusions by the definition in Lemma 6.8. External induction thus gives validity of the root. For a code p satisfying Prf_{A,S}, that root is the sentence represented by s = G_ℕ(c_{A,S})(p). The function e_K(p)=s with codomain Th(K) has the required composite and is unique by injectivity of ι_K. If s and G_ℕ(ν)(s) both lay in Th(K), K would satisfy a sentence and its negation. This proves the separate disjointness assertion. Γ need not be PA or true in ℕ. No assumption on the effectiveness of K or its truth set is used.

## Local editorial judgment

The distinction between ℕ and K already appears before Lemma 7.5, and the proof of 7.6 states the all-assignments invariant before inspecting the rules. Keep those sentences and the binder case split. One optional local improvement, at sections/06-interpretation-in-models.tex:297, is to close the proof of the code assertions with this sentence: “Interpreting the algorithms of Proposition 6.7 in ℕ gives the two asserted codes, with the formula algorithm restricted to its successful branch.” The statement itself already cites 6.7 for the representability, so this is expository. An optional statement-level clarification in 7.6 would replace “and let K ⊨ Γ” with “and let K be an arithmetic-language structure satisfying Γ, with equality interpreted as identity.” The context already imposes that convention. No rearrangement is warranted.

Knuth–Larrabee–Roberts, Stanford report, §1 points 5 and 10–11 (printed p. 2), discusses theorem self-containment and connected explanatory prose. §4 (printed p. 9) allows judgment about the position of definitions. This supports retaining the local introductions and the existing prose identifying the roles of ℕ and K. The logical judgments above were obtained from the displayed rules and the proof, independently of those editorial principles.

## Answers to the fixed questions

1. In Lemma 7.2 the first idempotent c has predicate C. It goes to the second, odd-tagged summand, i₁. The predicate C′ for c′ goes to the first, even-tagged summand, i₀.
2. No blanket invariance under changing a variable in a term holds. When the binder equals x, shadowing makes the original update irrelevant. When x is absent from the body, substitution does nothing. When the binder y is different and x occurs free in the body, admissibility requires y to be absent from t. Only that last branch uses term-value invariance under reassignment of y.
3. ℕ interprets the proof predicate and conclusion morphism. The first-order structure K ⊨ Γ evaluates the finite formula at each node under assignments ℕ→|K|. The sentence at the root is true in K.
4. For E=∅, the equality set of indices is empty for every family and cannot belong to a proper ultrafilter. Thus the target equalizer is empty. Nonempty I gives E^I=∅, so the source is empty as well.
5. The inclusion is ι_{K,U}=η_S ∘ Ult_U(ι_K) from Ult_U(Th(K)) to G_M S. The first map sends a class of true-sentence codes into Ult_U(G_ℕ S). The comparison η_S identifies that sentence ultrapower with G_M S.

## External checks

Hájek–Pudlák, 0.7–0.12, printed pp. 7–8, verifies the three actual propositional axioms in the publisher’s excerpt, as well as the usual satisfaction conventions and completeness theorem. https://assets.cambridge.org/97811071/68411/excerpt/9781107168411_excerpt.pdf

Holly P. Hirst and Jeffry L. Hirst, *A Primer for Logic and Proof*, 2015, §§2.11–2.12 and 3.1, especially printed pp. 51, 64. Their Axioms 4–5 give the free-for and distribution restrictions, and §3.1 gives equality principles with variables. Appendix A.5 expressly adapts the latter to term parameters. https://www.appstate.edu/~hirstjl/primer/hirst.pdf

Knuth–Larrabee–Roberts, Stanford report *Mathematical Writing*, §§1 and 4. https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf

Scope is §7.3's substitution and soundness, the named dependencies and applications, and the fixed questions. The supplied manuscript PDF was checked for labels and printed pagination. No compilation, novelty review, whole-paper audit, or formal verification is claimed.
