/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingCylinders

/-! # Coding choices in Lemma 9.1 -/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding

example (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) :
    ∃ boxes : Word → List Cut.Boxes.BoxCode, Computable boxes ∧
      ∀ s, Cut.Boxes.union (boxes s) = decodeName b '' cylinder s :=
  cylinder_boxes b hb

example (E : ℕ → Bits → ℕ → Part ℕ) (hE : EffectiveEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) :
    ∃ d : ℕ, ∀ z : Point, ∀ p : Bits, decodeName b p = z → ∀ e n m : ℕ,
      m ∈ E d p (b (e, n)) ↔ ∀ q : Bits, decodeName b q = z → m ∈ E e q n :=
  unanimity hE b b hb hb

#print axioms cylinder_boxes
#print axioms compiler
#print axioms computable_inverse
#print axioms unanimity

end CategoricalEssentialIncompleteness.V46.Miller.Coding
