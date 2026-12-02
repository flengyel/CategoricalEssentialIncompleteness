/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MachineOracleTuring

/-! # Constant parameters of oracle endomorphisms -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.RestrictionCategory

namespace CategoricalEssentialIncompleteness.LocalConnectedness.OracleComputation.Restricted

attribute [instance 2000] nativeRestriction

/-- For each endomorphism choose a single ordinary program computing its extension
and a single oracle machine recognizing its domain. The constant map with their
paired index is idempotent and total and computes the endomorphism after the
second projection. -/
theorem constant_parameter_for_endomorphism (S : Set ℕ) (u : N S ⟶ N S) :
    ∃ (e m : ℕ) (r : N S ⟶ N S),
      (∀ x y, y ∈ u.val x ↔ machineDomain S m x ∧ y ∈ ordinaryEval e x) ∧
      (∀ z, r.val z = Part.some (Nat.pair e m)) ∧
      isTotal r ∧ r ≫ r = r ∧
      productMap r (𝟙 (N S)) ≫ machineTau S = second (N S) (N S) ≫ u := by
  obtain ⟨f₀, hf, he⟩ := u.extension
  obtain ⟨t, _, ht⟩ := ordinary_program_specialization
    (α := ℕ) (f := fun z => f₀ z.2) (hf.comp Computable.snd)
  obtain ⟨m, hm, _⟩ := machine_specialization S (p := fun x => (u.val x).Dom) u.domain
  let e := t 0
  have index (x y : ℕ) :
      y ∈ u.val x ↔ machineDomain S m x ∧ y ∈ ordinaryEval e x := by
    rw [hm, show ordinaryEval e x = f₀ x from ht 0 x]
    exact he.mem_iff x y
  let r : N S ⟶ N S := totalFromFunction (fun _ => Nat.pair e m) (Computable.const _)
  refine ⟨e, m, r, index, fun _ => rfl, totalFromFunction_total _ _, ?_, ?_⟩
  · apply Arrow.ext
    funext z
    change (Part.some (Nat.pair e m)).bind (fun _ => Part.some (Nat.pair e m)) = _
    rw [Part.bind_some]
    rfl
  · apply hom_ext_mem
    rintro ⟨z, x⟩ y
    have simulated (x y : ℕ) : y ∈ (machineTau S).val (Nat.pair e m,x) ↔ y ∈ u.val x := by
      rw [mem_machineTau, Nat.unpair_pair]
      exact (index x y).symm
    simpa only [comp_val, productMap_val, id_val, r, totalFromFunction, ofPartrec,
      second_val, Part.bind_some, Part.map_some] using simulated x y

end CategoricalEssentialIncompleteness.LocalConnectedness.OracleComputation.Restricted
