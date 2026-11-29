# Independent writing review 1

The initial-algebra addition answers the attachment's substantive request, while the restored Preface purpose needs one location correction before acceptance.

Reviewed independently against the candidate snapshot based on d24bbc1, digest de0e41909d1826fbf5fbde5e8057c141ba3d232c8de33dcc5b16bc4d86384bfa. Read KLR §1 and §§15–17. No peer report consulted. Pasted text(5) and Pasted text(6) are identical. The attachment contains three actionable recommendations, each with illustrative alternatives. Its repeated ‘no minor corrections’ passages introduce no additional corrections.

## Required correction

In preface.tex, the purpose sentence says that these theories are constructed ‘internal to the recursion category itself.’ The next paragraph and abstract correctly place them in its restriction idempotent completion. Replace the purpose sentence with ‘The purpose of this monograph is to construct such theories internally in the restriction idempotent completion of a recursion category.’ This retains the restored assertion/refutation purpose and makes the location agree across the three openings. The syntax and derivation construction takes place in the total category of that completion.

## Minor recommendations

1. In A.1, explicitly quantify the starting slice and its coefficients. Suggested sentence before the final pullback argument, ‘The same construction starts in any slice D/P, with coefficients and rule morphisms in that slice, and is preserved by pullback along every u:P′→P.’ The present statement and proof support that scope, but the immediately preceding definition only explains constants pulled back from 1. This sentence prevents importing that narrower scope into the sufficient condition.
2. Near Table 1, explicitly connect arbitrary-atom presentations P_X with Theorem 4.7 and Corollary 4.8, and connect its last row to §5. The present new paragraph explains the Miller signature and propositional endpoint, but these two theorem links would complete the dependency navigation requested by the attachment. A separate diagram would duplicate the table and paragraph.

## Four question answers

1. At n=0, Q^0=F^0=1 and q^0=1_1. The displayed pullback therefore gives B_0(Q,q)≅R_0. Under that isomorphism a_0 is the identity and b_0 is the terminal map. Its conclusion map is q_0:R_0→F. It is independent of Q, and it retains the nullary rule instances as leaves. It is not the terminal object unless R_0 itself is terminal.
2. The preserved colimit is the sequential colimit L of 0→H0→H²0→⋯. Write its injections j_n:H^n0→L. Preservation by H makes HL the colimit of H0→H²0→⋯, and the shifted cocone j_(n+1) induces α:HL→L with α H(j_n)=j_(n+1). Cofinality of the tail makes α invertible. For h:HB→B, define g_0:0→B uniquely and g_(n+1)=h H(g_n). They form a cocone, so a unique g:L→B satisfies g j_n=g_n. The algebra equation gα=hHg follows by precomposing with the jointly epimorphic H(j_n). Every algebra morphism has these same composites by induction, establishing uniqueness. Adámek's 1974 free-algebra algorithm starts W_0=A, W_(m+1)=A+FW_m. Taking A=0 gives this initial chain up to the unit isomorphisms. The candidate supplies its stronger sequential-colimit-preservation hypothesis directly, so it does not rely on the paper's separate sufficient criterion involving unions of subobjects and a map FA→A. Checked against the original article, pp. 590–593, https://dml.cz/bitstream/handle/10338.dmlcz/105583/CommentatMathUnivCarol_015-1974-4_2.pdf.
3. No. Fixing a starting slice D/P permits arbitrary coefficient objects and rule morphisms over P. Pullback along u:P′→P preserves the chain and its colimit for those data. They need not descend to objects over 1. Sequential colimits and finite-limit commutation pass to slices. For derivations the relevant slice is then (D/P)/F, equivalently D/F with the specified map F→P. A varying axiom subobject can consequently remain a varying coefficient throughout. The wording recommendation above makes the already valid quantifier explicit.
4. ‘Such theories’ means theories in which the first of the two diagonal domains specifies atoms asserted and the second specifies atoms refuted. Its antecedent is supplied by the immediately preceding sentence. The following paragraph places these theories in the restriction idempotent completion, consistently with the abstract and Introduction. The word ‘itself’ in the purpose sentence therefore creates a genuine mismatch. The correction above removes it without broadening the purpose to unrelated internal theories.

## Disposition of every attachment recommendation

| Request | Candidate disposition | Remaining action |
|---|---|---|
| Brief sufficient categorical condition for initial syntax/list/derivation algebras | A.1 gives sequential colimits commuting with finite limits, and proves preservation by slice change | Make arbitrary starting slices explicit as above |
| Illustrative list-arithmetic pretopos or parameterized-list alternative | Those were examples of possible sufficient conditions, not additional required hypotheses. Parameterized list objects alone do not supply every varying inference initial algebra | Retain the proved sequential-colimit condition |
| More intuition on standard recursive versus syntactic separation | Appendix D.2 now proves the stronger counterexample of PA-provably disjoint predicates with both standard domains empty and syntactically inseparable; Introduction cites it | Complete |
| Suggested example with standard disjointness unprovable in PA | Such predicates do not constitute a disjoint source pair unless disjointness is provable. The proved counterexample respects the source assumption and addresses the actual boundary | Explicitly record this resolution in the response ledger |
| Narrative around Table 1 or roadmap diagram | Table paragraph distinguishes ordered fields with c_n from P_X and the propositional endpoint from variable-dependent first-order construction | Add the two explicit abstract-theorem links above; diagram unnecessary |

Confidence: High on these writing and construction checks. This report does not independently certify the entire 108-page manuscript or the attachment's sweeping verification claims.
