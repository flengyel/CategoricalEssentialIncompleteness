/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxInternalPaths

/-! # The equality edge and the Appendix A.1 constructor comparisons -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46
open SyntacticPredicates SyntaxLabelRecords SyntaxLabelRecords.StackEdges
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ) (s : M) :
    nodeSource (termShape V σ d) (formulaShape V π d) ((Constructor.equality (d := d)).polynomialRecord 0) s =
      adjoin 0 (adjoin 0 s) ∧ target ⟪(Constructor.equality (d := d)).polynomialRecord 0,s⟫ = adjoin 1 s := by
  simpa [Constructor.rule, TwoSortedSyntaxRules.Constructor.input, TwoSortedSyntaxRules.Constructor.output,
    TwoSortedSyntaxRules.Constructor.arity, premiseSorts] using (Constructor.equality (d := d)).edge_sorts V σ π 0 s

#print axioms TwoSortedSyntaxRules.internalPathIso
#print axioms TwoSortedSyntaxRules.internal_constructor
#print axioms Constructor.edge_sorts
#print axioms final_lower
#print axioms StackEdges.internal_path_square
#print axioms StackEdges.internalPathOver
#print axioms NumericalNamed.SortPaths.internal_path_square
#print axioms NumericalNamed.SortPaths.internalPathOver
end CategoricalEssentialIncompleteness.V46
