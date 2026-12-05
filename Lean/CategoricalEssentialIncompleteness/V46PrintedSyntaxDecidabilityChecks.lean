/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedSyntaxDecidability

/-! # Numerically decidable word membership at either sort -/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open NumericalCoordinates
example (σ π : ℕ → EnumerableCarriers.Total) (d : ℕ)
    (hσ : ∀ k ≤ d, ComputablePred (· ∈ (σ k).obj.support))
    (hπ : ∀ k ≤ d, ComputablePred (· ∈ (π k).obj.support)) (s : Bool) :
    ComputablePred (fun z : ℕ => (printedCarrier d (codedPredicate NumericalNamed.variableObject)
      (fun k => codedPredicate (NumericalTuples.unary (σ k)))
      (fun k => codedPredicate (NumericalTuples.unary (π k))) s).val.Evalb ![z]) :=
  numerical_printed_membership σ π d hσ hπ s

#print axioms printed_membership_iff
#print axioms numerical_printed_membership
#print axioms variable_without_label
end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
