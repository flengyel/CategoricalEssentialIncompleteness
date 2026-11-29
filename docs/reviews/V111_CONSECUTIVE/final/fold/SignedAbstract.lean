module

public import CategoricalEssentialIncompleteness.V46ArithmeticSignedTheory

/-! # The arithmetic theory identified in the abstract -/

@[expose] public section

noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46

namespace SignedAbstractCheck

local notation "P" => ArithmeticSignedTheory.presentation
local notation "T" => ArithmeticSignedTotal.theory P
local notation "ν" => ArithmeticSignedTotal.negation P

theorem diagonal_signed_theory (hPA : Entailment.Consistent 𝗣𝗔) :
    Inseparable (SplitObject.includedIdem ArithmeticDiagonalCodes.a0)
      (SplitObject.includedIdem ArithmeticDiagonalCodes.a1) ∧
    (T).val ⊓ (Subobject.pullback ν).obj (T).val = ⊥ ∧
    ∀ U : FirstOrderReflection.Theory (ArithmeticSignedTotal.proofs P),
      (T).val ≤ U.val → U.val ⊓ (Subobject.pullback ν).obj U.val = ⊥ →
      U.val ⊔ (Subobject.pullback ν).obj U.val ≠ ⊤ :=
  ArithmeticSignedTheory.printed_statement hPA

theorem diagonal_generation :
    (T).val = FirstOrderReflection.generated (ArithmeticSignedTotal.proofs P)
      ((Subobject.«exists» (ArithmeticSignedTotal.atom P)).obj ArithmeticSignedTotal.positive ⊔
        (Subobject.«exists» (ArithmeticSignedTotal.atom P ≫ ν)).obj
          ArithmeticSignedTotal.negative) := rfl

end SignedAbstractCheck
