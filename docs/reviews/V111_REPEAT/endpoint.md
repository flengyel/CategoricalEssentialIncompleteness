# Endpoint erasure

**Conclusion.** Proposition `prop:fork-first-order-conservative` proves `T_f ≤ k* T_p` and `j* T_f = T_p`. The first relation is strict at both endpoints, hence in the functor category. The witness is the same closed equality sentence at all three components, because the transition morphisms fix numerical variable names. This is a useful addition immediately after the proposition's proof. It distinguishes restriction to the embedded fragment from pullback along erasure with one explicit sentence.

**Suggested text.** “The inclusion $T_{\mathrm f}\leq k^*T_{\mathrm p}$ is strict at each endpoint. Take distinct variables $x,y$ and let $\chi=\forall x\,\forall y\,(x=y)$. For $i=1,2$, $k_i(\chi)=\top\in(T_{\mathrm p})_i$. On a two-element domain, interpret equality as identity and take $P_v$ to be true precisely for $v\in A_i$. All positive and negative axioms hold since $A_i\cap B_i=\varnothing$, whereas $\chi$ is false. Soundness therefore gives $\chi\notin(T_{\mathrm f})_i$. Thus $j^*T_{\mathrm f}=T_{\mathrm p}$ even though $T_{\mathrm f}<k^*T_{\mathrm p}$.” The final restatement may be dropped. A shortened version can use “at either endpoint” and omit the final sentence. This is one global sentence, not two choices of witnesses.

The domains $A_i$ are c.e. and recursively inseparable from $B_i$. Formulas with free variables in either proposed derivation must be valid under *every* assignment, which induction preserves under generalization. Truth of nullary atoms is independent of assignments. Soundness only uses an ordinary external structure. It does not require a recursive truth assignment, an internal Boolean arrow, membership decision procedures, or a single compatible natural transformation of models. If one prefers a decidable structure, interpret precisely the finitely many labels of the positive leaves of a proposed proof as true. Disjointness makes its negative leaves true as well. A singleton with the same atom interpretation also refutes the negation of the witness. This last assertion already follows from the printed erasure bound and consistency, because erasure commutes with negation.

**Lean scope.** The existing `V46.ForkFirstOrderApplication.printed_statement` ends with endpoint incompleteness, with external quantification over extensions and an unspecified sentence. `V46.ForkConservativeRestriction.conservativity` identifies the pullback under `embedding`. `V46.ForkErasureClosure.formula_le` gives the upper bound under `erase`. `V46.ForkFirstOrderErasure.equality` and `.quantifier` compute the erasure of our witness, and `V46.ForkPropositionalProofs.truth` supplies the proof of its erasure. No existing declaration located states proper inclusion for the two sentence subobjects. `V46.NamedPlainSemantics.valid_logicalAxioms` and related ordinary-model results concern the named arithmetic presentation, not endpoint theorem membership. `V46.NullaryBooleanValuation` forms an internal Boolean assignment that makes equality always true, so cannot supply this countermodel. No evidence from the status reports was used to infer the mathematics.

## Runnable review attachment and WSL2 obligation

`EndpointErasureCheck.lean` imports the ordinary project modules for Proposition 10.8 and categorical list deletion. All 601 recursively imported project-local Lean source files matched their Git blobs in frozen baseline tree `4adaeeefb69e11a0ce2e9771f36a52c902b51d3e`, commit `2d925c58b29ef298200bc3184562a977f17afeac`. The project pins `leanprover/lean4:v4.35.0-rc2`.

The attachment defines `V46.ForkErasureWitness.witness i` on the original `NumericalTuples.Point (ForkEndpointSentences.carrier i)`. It constructs the formula from the two variable constructors, equality and both quantifiers. The proof of `quantifiedEquality_closed` computes the free-variable list, allowing a lift to the original sentence pullback. `names_distinct` checks the numerical variable names 0 and 1 at both endpoints. `erase_quantifiedEquality` computes the result as the original propositional truth theorem, and `witness_in_erasedEndpoint` proves endpoint preimage membership. `sentence_le` and `endpoint_subset` give the two weak inclusions. `endpoint_strict_of_nonmembership` and `global_strict_of_endpoint` discharge the order-theoretic conclusions *under* the explicit nonmembership premise. The attachment assumes no new axiom. Each of the seven printed dependencies lists only `propext`, `Classical.choice`, and `Quot.sound`.

The outstanding unconditional WSL2 goal, in namespace `CategoricalEssentialIncompleteness.V46.ForkErasureWitness`, has this exact type:

```lean
∀ i : Bool, witness i ∉ ForkEndpointSentences.theorems i
```

Here `theorems i` is the set-theoretic range of the actual generated first-order theory inclusion evaluated at `node i`. A direct instantiation of an existing theorem was not found. The named standard-model soundness results apply to the arithmetic predicate presentation. The nullary Boolean valuation on the fork collapses every equality to truth. Neither has the required endpoint validity conclusion for ordinary, possibly nonrecursive, atom assignments on a two-element individual domain.

To close the goal, interpret the actual endpoint formula points in the two-element structure of the printed proof and identify the interpretation of `witness i` with its named formula. Verify truth in every assignment for the seven logical schemes (including admissible substitution and the free-variable condition), truth of the signed leaves, and truth preservation by both rules in the original finite derivation carrier. `NumericalDiagramDerivations.componentIso` relates the evaluation of the actual fork proof algebra to the numerical derivation algebra. `NamedFiniteSyntax.Formula.holds_substitute` supplies the ordinary named-tree substitution theorem after identifying the endpoint syntax and substitutions. The evaluation/decoding and soundness assertions at these types require a further comparison. Setting the two bound individuals to `false` and `true` then gives the contradiction. The countermodel and the manuscript proof do not depend on this remaining formal comparison.

From anywhere in the checked-out repository, run these commands with its pinned Lean toolchain.

```bash
set -e
repo_root=$(git rev-parse --show-toplevel)
review="$repo_root/docs/reviews/V111_REPEAT"
replay=$(mktemp -d)
cp "$review/evidence/EndpointErasureCheck.lean.txt" "$replay/EndpointErasureCheck.lean"
cd "$repo_root/Lean"
lake build +CategoricalEssentialIncompleteness.V46ForkFirstOrderApplication +CategoricalEssentialIncompleteness.V46CategoricalDeletionLaws
lake env lean -DwarningAsError=true -R "$replay" -o "$replay/EndpointErasureCheck.olean" "$replay/EndpointErasureCheck.lean"
base_lean_path=$(lake env printenv LEAN_PATH)
lake env env LEAN_PATH="$replay:$base_lean_path" leanchecker -v EndpointErasureCheck
```

The focused dependency build completed successfully (2,275 Lake jobs in the build plan). The review module compiled with `-DwarningAsError=true` and the separate `leanchecker -v EndpointErasureCheck` replay returned exit code zero. This focused replay covers the witness construction and stated implications; the full-project WSL2 replay is independent of it.

[Checked witness](evidence/EndpointErasureCheck.lean.txt) · [Declaration output and replay](evidence/endpoint-replay.log) · [Separate kernel replay](evidence/endpoint-kernel.log) · [Dependency build log](evidence/endpoint-kernel-deps.log.gz)
