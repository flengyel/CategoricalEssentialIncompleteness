/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerHalfRepresentations

/-! # Applications of two binary representations of one half at a Miller coordinate -/

@[expose] public section

noncomputable section
open Set Encodable
namespace CategoricalEssentialIncompleteness.V46.Miller.CutDigits

open OracleProgram

example (a : Point) (ha : IsMiller a) :
    ∃ p q : Bits, p ∈ representations a ∧ q ∈ representations a ∧
      (∀ j, p (Nat.pair halfIndex j) = halfRow false j ∧
        q (Nat.pair halfIndex j) = halfRow true j) ∧
      (∀ n ≠ halfIndex, ∀ j, p (Nat.pair n j) = q (Nat.pair n j)) ∧
      halfIndex ∈ separator p ∧ halfIndex ∉ separator q :=
  two_separators (a := a) (ha := ha)

end CategoricalEssentialIncompleteness.V46.Miller.CutDigits

open CategoricalEssentialIncompleteness.V46.Miller.CutDigits
#print axioms halfIndex_eval
#print axioms half_coordinate
#print axioms halfRow_value
#print axioms replaceRow_represents
#print axioms two_separators
