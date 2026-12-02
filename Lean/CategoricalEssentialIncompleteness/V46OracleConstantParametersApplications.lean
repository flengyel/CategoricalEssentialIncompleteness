/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46OracleConstantParameters

/-! # Applications of constant parameters of oracle endomorphisms -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory
namespace CategoricalEssentialIncompleteness.LocalConnectedness.OracleComputation.Restricted

example (S : Set ℕ) (u : N S ⟶ N S) :
    ∃ (e m : ℕ) (r : N S ⟶ N S),
      (∀ x y, y ∈ u.val x ↔ machineDomain S m x ∧ y ∈ ordinaryEval e x) ∧
      (∀ z, r.val z = Part.some (Nat.pair e m)) ∧
      isTotal r ∧ r ≫ r = r ∧
      productMap r (𝟙 (N S)) ≫ machineTau S = second (N S) (N S) ≫ u :=
  constant_parameter_for_endomorphism (S := S) (u := u)

end CategoricalEssentialIncompleteness.LocalConnectedness.OracleComputation.Restricted

#print axioms CategoricalEssentialIncompleteness.LocalConnectedness.OracleComputation.Restricted.constant_parameter_for_endomorphism
