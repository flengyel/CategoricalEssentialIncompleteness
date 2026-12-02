/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalSyntaxMembership
public import CategoricalEssentialIncompleteness.V46PrintedSyntaxAlgebra

/-! # Deciding the printed word carriers on arbitrary inputs in Proposition 8.8 -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax NumericalCoordinates

theorem printed_membership_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ) (s : Bool) (z : M) :
    (printedCarrier d V σ π s).val.Evalb ![z] ↔
      (Postfix.plainCarrier s (termShape V σ d) (formulaShape V π d)).val.Evalb ![toPolynomialWord d z] ∧
        fromPolynomialWord d (toPolynomialWord d z) = z := by
  rw [← Postfix.carrier_plain_model]
  constructor
  · intro h
    obtain ⟨hz, hn⟩ := (printedCarrier_eval d V σ π s z).mp h
    exact ⟨hn, from_to V σ π d z hz⟩
  · rintro ⟨hn, he⟩
    simpa only [he] using native_to_printed d V σ π s (toPolynomialWord d z) hn

theorem computable_printed_carrier (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ) (s : Bool)
    (h : ComputablePred (fun w : ℕ =>
      (Postfix.plainCarrier s (termShape V σ d) (formulaShape V π d)).val.Evalb ![w])) :
    ComputablePred (fun z : ℕ => (printedCarrier d V σ π s).val.Evalb ![z]) := by
  classical
  have hp : ComputablePred (fun z : ℕ =>
      (Postfix.plainCarrier s (termShape V σ d) (formulaShape V π d)).val.Evalb ![toPolynomialWord d z]) :=
    (h.decide.comp (toWord_primrec d).to_comp).computablePred
  have he : ComputablePred (fun z : ℕ => fromPolynomialWord d (toPolynomialWord d z) = z) :=
    (Primrec.eq.comp ((fromWord_primrec d).comp (toWord_primrec d)) Primrec.id).computablePred
  refine (Computable.computablePred ?_).of_eq (fun z => (printed_membership_iff V σ π d s z).symm)
  exact (Primrec.and.to_comp.comp hp.decide he.decide).of_eq (by simp)

theorem numerical_printed_membership (σ π : ℕ → EnumerableCarriers.Total) (d : ℕ)
    (hσ : ∀ k ≤ d, ComputablePred (· ∈ (σ k).obj.support))
    (hπ : ∀ k ≤ d, ComputablePred (· ∈ (π k).obj.support)) (s : Bool) :
    ComputablePred (fun z : ℕ => (printedCarrier d (codedPredicate NumericalNamed.variableObject)
      (fun k => codedPredicate (NumericalTuples.unary (σ k)))
      (fun k => codedPredicate (NumericalTuples.unary (π k))) s).val.Evalb ![z]) :=
  computable_printed_carrier _ _ _ d s (NumericalSyntaxMembership.numerical_word_membership σ π d hσ hπ s)

/-- The word whose only record contains the variable tag and no label fails the carrier test. -/
theorem variable_without_label (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ) (s : Bool) :
    ¬ (printedCarrier d V σ π s).val.Evalb ![ExponentialLists.cons (ExponentialLists.cons (0 : ℕ) 0) 0] := by
  intro h
  have hm := (printedCarrier_eval d V σ π s _).mp h
  obtain ⟨c, l, hr, _⟩ := (printedCoefficients_iff V σ π d _).mp hm.1 0 (by simp)
  simp only [ExponentialLists.entry_cons_zero] at hr
  have ht := congrArg (fun z : ℕ => ExponentialLists.entry z 0) hr
  have hc : c = .variableName := Constructor.tag_injective (by simpa [Constructor.tag] using ht.symm)
  subst c
  have hl := congrArg (ExponentialLists.length (M := ℕ)) hr
  simp [Constructor.labelled] at hl

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
