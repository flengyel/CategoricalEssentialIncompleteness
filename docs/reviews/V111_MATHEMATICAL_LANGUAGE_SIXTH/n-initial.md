# N — independent initial report

The 31 assigned numbered proofs in §§6–8 and Appendix D support their statements, conditional on the mathematical inputs identified in n-proofs.md. I recommend three local revisions. None changes a numbered assertion or the scope of a formal result. This is a manuscript proof review, with no formal proof execution.

## Findings and replacements

**N1. Lemma 6.8, proof, paragraph defining P(d).** The words “the tuple of conclusions” use the values at the premise nodes before specifying their witnesses in the arithmetic formula. The adjacent sentence describes the value of the conclusion program but does not explicitly bind one conclusion code per node. The proof works by an existential sequence of such values. Replace the sentences from “Define P(d) to hold” through “a Σ₁ formula for P” with the following.

> For a tree code d, let P(d) assert that there is a sequence assigning a conclusion code z to each node in the traversal order. At a node of arity n and label r, require Cₙ(r), Gᵥₙ(r,z), and Gᵤₙ(r,tupleₙ(z₁,…,zₙ)), where z₁,…,zₙ are the assigned conclusions of its premise derivations in order. At arity zero the premise code is 0. By Lemma 6.4 the membership and computation tests at all nodes have a single Σ₁ presentation.

In TeX include the tree-code condition in P(d) itself: “Let P(d) assert that d is a tree code and that a sequence assigns ….” The assignment is existential, and the subsequent definition of the binary root graph C(d,z) is unchanged. Explicit witnesses explain why nondecidable membership of a rule label causes no problem.

**N2. After Proposition 8.5, paragraph defining the uniform provability predicate.** The isomorphism w from the predicate presentation to the derivation object and the numerical output variable w of its encoded graph occur in consecutive displays. Their types differ, but the notation suggests a connection between them. In “Choose … an isomorphism w:J(P₀)→Dˢ” and “J(γ_c)=v⁻¹cw”, rename only that isomorphism to b, yielding “an isomorphism b:J(P₀)→Dˢ” and “J(γ_c)=v⁻¹cb”. Keep w as the numerical output variable in Gₐ꜀(d,w). No symbol b is in scope in this paragraph.

**N3. Theorem 8.6, proof after the specialization n=Fℕ(g)(e).** The proof introduces another structure K solely to establish disjointness for this fixed consistent index. Proposition 8.5 and the standard coding of finite derivations already give exactly this inference. Replace “Choose a first-order structure … Hence the two predicates have disjoint truth sets in ℕ” with the following.

> By Proposition 8.5 and the standard interpretation of finite derivations, C(e,x) holds in ℕ exactly when Γₑ proves the sentence with code Θ(x), and C′(e,x) holds exactly when Γₑ proves its negation. Consistency of Γₑ therefore makes their truth sets disjoint.

This shortens one proof while retaining K in Theorem 8.3, where K actually produces the soundness factorization required for the argument via ultrapowers.

## Audit judgments

- **Meaning and hypotheses.** The transfer of the *numeral-instance* implications uses M≡ℕ. The search lift has a weaker and different hypothesis: disjointness in the particular model of PA. The raw standard interpretation does not reflect all equalities between restriction idempotents. The three scopes are correct.
- **Proof and external support.** The accompanying ledger gives individual calculations for all 31 numbered results. I checked the earlier abstract results' stated hypotheses against their applications here. Their proofs are assigned separately. Keisler's Theorem 3.1 confirms the formula-with-parameters form of Łoś used here. After initial filing I read Montagna's original pp. 108 and 115 Note 1 in the facsimile. The universal evaluation and use of formalized s-m-n are explicit on p. 108. The existential Kleene computation/output graph is explicit on p. 115. The particular least-stage evaluator and object pairing are the manuscript's own choices, as distinguished in the updated 6.1 record. This source supplement leaves the initial findings and vote unchanged.
- **Terminology and variables.** Retain “tree”, “root”, “stack”, “path”, “fiber”, and “lift” in the passages examined: each denotes a defined mathematical or computational object with a specified operation. N1 gives the arithmetic content of checking a whole tree. N2 distinguishes the isomorphism from the output variable.
- **Repetition and compression.** N3 removes an unnecessary auxiliary structure. In 8.5 retain the proof that the lifted slice morphism satisfies the algebra equation; fullness alone does not prove this. In D.3 retain both PA-provable disjointness and emptiness in ℕ; one conclusion cannot replace the other.
- **Historical exposition and presentation.** Distinguish the historical comparisons with Pour-El, Bernardi, and Smullyan from the proof of the uniform theorem. I did not independently authenticate those historical attributions. No new claim about a cited author's result is necessary for the proposed repairs.
- **Cross-references and formal scope.** The numeral assignment, theorem and refutation images, and proof-search polarity agree across §§7–8. An algebra isomorphism is required in 8.5 before pulling back the underlying slice object to sentences. The paper-to-Lean comparison outside these sections and the accuracy of release metadata are outside my assigned examination.

I personally consulted Knuth, Larrabee and Roberts, §1, particularly the distinction between complementary restatements and needless repetition, and the discussion of naming and presentation in the later “Preparing books for publication” lectures (§§7–8). The second instruction is directly relevant to the two meanings of w in N2. [Stanford report](https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf)

## Four factual answers

1. In Theorem 4.5 apply monotonicity of Gen_Q σ_! to A≤Gen_P(A), obtaining Gen_Q(σ_!A)≤σ_# Gen_P(A). The opposite inclusion was obtained from the Q-theory generated by σ_!A and its inverse image. Apply the resulting identity for ρ to σ_!U to get ρ_#σ_#U=Gen_R(ρ_!σ_!U)=(ρσ)_#U.
2. In Proposition 8.5 fullness of Ξₑ lifts the underlying pair of slice arrows. Faithfulness gives uniqueness of that lift and reflects equality of the two sides of the algebra equation. Naturality of ξ identifies the equation after applying Ξₑ with the pair of component algebra equations. Full faithfulness is also used to lift the conjugated structure arrow in essential surjectivity.
3. For every representation of a, the same oracle program diverges on malformed codes. It halts on the valid empty list since there is no entry to test. On a valid list with an entry outside X that entry is never accepted, so the whole computation diverges. Otherwise a finite list of accepted entries completes all tests, hence the oracle-relative domain is List X for each representation.
4. Evaluation at the distinguished element is a bijection Hom(Hⱼ,Y)≅Yⱼ. Two elements determining the same image under fⱼ give two arrows whose composites have the same distinguished value in Z, hence are equal by the corresponding bijection for Z. Monicity of f gives equality of the arrows into Y; their distinguished values are the original elements.

**Vote.** No finding in the assigned material invalidates or requires altering a numbered mathematical statement. Retain the three proof-exposition corrections above. This vote is scoped to the assigned statements and does not certify the entire monograph.
