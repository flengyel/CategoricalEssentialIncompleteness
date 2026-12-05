/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedDeductionTable

/-! # Bounds on the original Df12 and Df13 arguments -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open BoundedDeductionTable

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

example (z w : M) : derives z w ↔
    ∃ C < 2*(w+1), rows z (log w) C ∧ deductionRule z {n | n∈C} w := derives_iff_table z w

example (D : 𝚺₀.Semisentence 2) (Q : 𝚺₀.Semisentence 3)
    (hd : ∀ w z : M, D.val.Evalb ![w,z] ↔ derives z w)
    (hq : ∀ z x w : M, Q.val.Evalb ![z,x,w] ↔ coordinateConclusion z x w) (z x w : M) :
    (first D Q).val.Evalb ![z,x,w] ↔ firstAccepted z x w := first_eval D Q hd hq z x w

#print axioms coordinate_le_log
#print axioms derives_iff_table
#print axioms test_of_rules
#print axioms first_eval

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
