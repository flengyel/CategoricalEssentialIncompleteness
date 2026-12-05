/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46OracleSeparatorLift

/-! # The counterexample to section lifting in Proposition C.1 -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.CoprodStruct
namespace CategoricalEssentialIncompleteness.LocalConnectedness.OracleComputation.Restricted

attribute [local instance 2000] nativeRestriction

/-- The two interpreted partial identities cover the nonzero interpreted identity. -/
theorem target_separator_join :
    (((rangeFunctor K).mapIdem separator ⊔ (rangeFunctor K).mapIdem separatorComplement).hom =
      (inclusion K).map (𝟙 (N K))) ∧ (inclusion K).map (𝟙 (N K)) ≠ 0 := by
  refine ⟨?_, inclusion_nonzero K⟩
  rw [((rangeFunctor K).map_complementary separator_complementary).cover, Idem.top_hom]
  exact ((inclusion K).map_id (N K)).symm

/-- A conditional with the prescribed two fibers exists. Every conditional
with those fibers is total and has no lift, whatever values it returns in each summand. -/
theorem specified_fibers :
    (∃ s : ℕ →. (ℕ ⊕ ℕ),
      (∀ n, (∃ y : ℕ, Sum.inl y ∈ s n) ↔ n ∉ A) ∧
      (∀ n, (∃ y : ℕ, Sum.inr y ∈ s n) ↔ n ∈ A)) ∧
    ∀ s : ℕ →. (ℕ ⊕ ℕ),
      (∀ n, (∃ y : ℕ, Sum.inl y ∈ s n) ↔ n ∉ A) →
      (∀ n, (∃ y : ℕ, Sum.inr y ∈ s n) ↔ n ∈ A) →
      (∀ n, (s n).Dom) ∧ ¬ ∃ ℓ : N K ⟶ coprod (N K) (N K), (inclusion K).map ℓ = s := by
  constructor
  · refine ⟨missingSection, ?_, ?_⟩
    · intro n
      change (∃ y : ℕ, Sum.inl y ∈ Part.some (switchValue n)) ↔ n ∉ A
      simp only [Part.mem_some_iff]
      by_cases hn : n ∈ A <;> simp [switchValue, hn]
    · intro n
      change (∃ y : ℕ, Sum.inr y ∈ Part.some (switchValue n)) ↔ n ∈ A
      simp only [Part.mem_some_iff]
      by_cases hn : n ∈ A <;> simp [switchValue, hn]
  · intro s h₀ h₁
    exact ⟨(total_and_noncomputable_of_output_summands s h₀ h₁).1,
      no_lift_of_output_summands s h₀ h₁⟩

end CategoricalEssentialIncompleteness.LocalConnectedness.OracleComputation.Restricted
