/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingHoms

/-! # Representation on coded source and target objects

The morphisms of the category in §9 remain the same under computable bijections
for the source and target carriers and a change of the oracle-program enumeration.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleComputation (Ty)
open OracleProgram

private def standard (X : Ty) : X.carrier ≃ ℕ :=
  ⟨X.toNat, X.fromNat, X.from_toNat, X.to_fromNat⟩

private def address {X : Ty} (i : X.carrier ≃ ℕ) : ℕ ≃ ℕ := (standard X).symm.trans i

private theorem address_computable {X : Ty} (i : X.carrier ≃ ℕ) (hi : Computable i) :
    Computable (address i) := hi.comp X.fromNat_computable

private theorem memMapped (v : ℕ ≃ ℕ) (u : Part ℕ) (n : ℕ) :
    v n ∈ u.map v ↔ n ∈ u := by
  constructor
  · intro h
    obtain ⟨m,hm,he⟩ := (Part.mem_map_iff _).mp h
    exact v.injective he ▸ hm
  · exact fun hn => (Part.mem_map_iff _).mpr ⟨n,hn,rfl⟩

/-- The typed correspondence also permits arbitrary computable numerical
bijections on both carriers. In particular, the product and coproduct
codes may use the manuscript's chosen recursive pairing. -/
theorem represented_with_codes {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (a : Point)
    (X Y : Ty) (iX : X.carrier ≃ ℕ) (iY : Y.carrier ≃ ℕ)
    (hx : Computable iX) (hy : Computable iY) (f : X.carrier → Part Y.carrier) :
    Uniform.Represented (Uniform.Family.ofPoint a) X Y f ↔
      ∃ e, ∀ p : Bits, decodeName b p = a → ∀ x y,
        y ∈ f x ↔ iY y ∈ E e p (iX x) := by
  let vx := address iX
  let vy := address iY
  have xeq (x : X.carrier) : vx (X.toNat x) = iX x := by simp [vx, address, standard, X.from_toNat]
  have yeq (y : Y.carrier) : vy (Y.toNat y) = iY y := by simp [vy, address, standard, Y.from_toNat]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨t,_,te⟩ := fromCanonical h
    obtain ⟨v,_,ve⟩ := compiler (computable_inverse vx (address_computable iX hx))
      (namePermutation_computable b hb) (address_computable iY hy)
    refine ⟨t (v d), fun p hp x y => ?_⟩
    rw [te, ve, ← xeq, ← yeq, Equiv.symm_apply_apply, memMapped]
    exact hd _ ((decodeName_canonical b p).trans hp) x y
  · rintro ⟨d,hd⟩
    obtain ⟨t,_,te⟩ := toCanonical h.toEffectiveEnumeration
    obtain ⟨v,_,ve⟩ := compiler (address_computable iX hx)
      (computable_inverse _ (namePermutation_computable b hb))
      (computable_inverse vy (address_computable iY hy))
    refine ⟨v (t d), fun p hp x y => ?_⟩
    rw [ve, te, xeq]
    have sy : Y.toNat y = vy.symm (iY y) := by rw [← yeq, Equiv.symm_apply_apply]
    rw [sy, memMapped]
    exact hd _ ((decodeName_inverse b p).trans hp) x y

end CategoricalEssentialIncompleteness.V46.Miller.Coding
