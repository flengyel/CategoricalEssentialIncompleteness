/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalEvaluation

/-! # Outputs of raw equational deductions

In §§56–57 of *Introduction to Metamathematics*, Kleene defines the raw
deduction test S₁ and selects its least passing number to obtain T₁.
A system with two distinct numeral axioms at the same input has raw
deductions returning each numeral.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.KleeneEquational

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational

noncomputable def twoFactSystem (x a b : ℕ) := tuple [factEquation x a, factEquation x b]

private theorem positive (x y : ℕ) : 0 < factEquation x y :=
  KleeneSystemCodes.primeTupleFrom_positive _ _

private theorem equation_valid (x y : ℕ) : isEquation (factEquation x y) := by
  have h := (system_iff [factEquation x y] (by simp [positive])).mp (initialFact x y).1.1
  exact h.2 _ (by simp)

private theorem same_principal (x a b y : ℕ) :
    principal (twoFactSystem x a b) = principal (singletonFact x y) := by
  have h : tupleLength (twoFactSystem x a b) = 2 :=
    tupleLength_literal _ (by simp [positive])
  have h' : tupleLength (singletonFact x y) = 1 :=
    tupleLength_literal _ (by simp [positive])
  rw [principal, h, principal, h']
  simp [twoFactSystem, singletonFact, factEquation, equation, fixedTriple, applyFunction,
    tuple, component_literal]

theorem twoFactSystem_deduction (x a b y : ℕ) (hy : y = a ∨ y = b) :
    successfulDeduction (twoFactSystem x a b) x (singletonFact x y) := by
  let xs := [factEquation x a, factEquation x b]
  have hp : ∀ n ∈ xs, 0 < n := by simp [xs,positive]
  have hs : isSystem (twoFactSystem x a b) := (system_iff xs hp).mpr (by simp [xs,equation_valid])
  refine ⟨(deduction_iff _ _).mpr (Or.inl ⟨hs,factEquation x y,?_,rfl⟩),?_⟩
  · change factEquation x y ∈ entries (tuple xs)
    rw [entries_literal xs hp]
    rcases hy with rfl | rfl <;> simp [xs]
  · simpa only [outputConclusion,same_principal x a b y] using (initialFact x y).2.1

/-- Df13 permits two different outputs for the same finite system and the same input. -/
theorem exists_distinct_deduction_outputs : ∃ e x q r : ℕ,
    successfulDeduction e x q ∧ successfulDeduction e x r ∧ rawOutput q ≠ rawOutput r := by
  exact ⟨twoFactSystem 0 0 1, 0, singletonFact 0 0, singletonFact 0 1,
    twoFactSystem_deduction _ _ _ _ (Or.inl rfl), twoFactSystem_deduction _ _ _ _ (Or.inr rfl),
    by simp only [fact_output]; decide⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational
