/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingHoms

/-! # Enumeration of axiom codes from every name

In the axiom condition of Theorem 9.7, one oracle index enumerates the prescribed
axiom codes uniformly in every name of the Miller sequence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleProgram

/-- A set is enumerable in the Miller point exactly when one index in the given
enumeration semidecides it on every name for the chosen pairing. -/
theorem enumerable_iff {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (a : Point) (Γ : Set ℕ) :
    Uniform.Enumerable (Uniform.Family.ofPoint a) (· ∈ Γ) ↔
      ∃ e, ∀ p : Bits, decodeName b p = a → ∀ n, n ∈ Γ ↔ (E e p n).Dom := by
  constructor
  · intro hΓ
    obtain ⟨d,hd⟩ := (represented_iff h b hb a .nat .nat _).mp
      (Uniform.Represented.identityOn .nat Γ hΓ)
    refine ⟨d,fun p hp n => ?_⟩
    have hg (y : ℕ) : (n ∈ Γ ∧ y = n) ↔ y ∈ E d p n := by
      simpa only [Part.mem_assert_iff, Part.mem_some_iff, exists_prop,
        OracleComputation.Ty.toNat] using hd p hp n y
    rw [Part.dom_iff_mem]
    exact ⟨fun hn => ⟨n,(hg n).mp ⟨hn,rfl⟩⟩, fun ⟨y,hy⟩ => ((hg y).mpr hy).1⟩
  · rintro ⟨d,hd⟩
    obtain ⟨t,_,ht⟩ := atCanonicalNames h.toEffectiveEnumeration b hb
    let c := Denumerable.ofNat Code (t d)
    have hfinite : Partrec (fun x : ℕ × List ℕ => finiteEval c x.2 x.1) :=
      finiteEval_partrec.comp
        (Computable.pair (Computable.pair (Computable.const c) Computable.snd) Computable.fst)
    refine ⟨fun x => (finiteEval c x.2 x.1).Dom, hfinite.dom_re, ?_, ?_⟩
    · intro n l l' hle hn
      obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hn
      exact Part.dom_iff_mem.mpr ⟨y,finiteEval_mono c hle n y hy⟩
    · intro p hp n
      have he := hd _ ((decodeName_inverse b p).trans hp) n
      rw [← ht] at he
      exact he.trans (eval_domain c p n)

end CategoricalEssentialIncompleteness.V46.Miller.Coding
