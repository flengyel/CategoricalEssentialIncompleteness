/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingIndices
public import CategoricalEssentialIncompleteness.V46MillerUniformComputations

/-! # Oracle representations of partial maps

A partial numerical map in §9 is represented by a single index on every name of the
point for either of the two effective oracle-program enumerations.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleComputation (Ty)
open OracleProgram

/-- On every formal object pair the same underlying partial functions are
morphisms at the same point. This identification preserves definedness and
every value, hence also the extensional identities and composition. -/
theorem represented_iff {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (a : Point)
    (X Y : Ty) (f : X.carrier → Part Y.carrier) :
    Uniform.Represented (Uniform.Family.ofPoint a) X Y f ↔
      ∃ e, ∀ p : Bits, decodeName b p = a → ∀ x y,
        y ∈ f x ↔ Y.toNat y ∈ E e p (X.toNat x) := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨t,_,ht⟩ := atForeignNames h b hb
    refine ⟨t d, fun p hp x y => ?_⟩
    rw [ht]
    exact hd _ ((decodeName_canonical b p).trans hp) x y
  · rintro ⟨d,hd⟩
    obtain ⟨t,_,ht⟩ := atCanonicalNames h.toEffectiveEnumeration b hb
    refine ⟨t d, fun p hp x y => ?_⟩
    rw [ht]
    exact hd _ ((decodeName_inverse b p).trans hp) x y

end CategoricalEssentialIncompleteness.V46.Miller.Coding
