/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerOracleTransport
public import Mathlib.Computability.RE

/-! # Unanimity for computable choices of coding

Lemma 9.1 allows a computable bijection for coding oracle names and a computable
bijection for pairing inputs to its single program.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleProgram

/-- The enumeration has a jointly effective evaluator and lists every oracle program.
Both conditions concern equality on all oracles with the same indices. -/
structure EffectiveEnumeration (E : ℕ → Bits → ℕ → Part ℕ) : Prop where
  evaluator : ∃ u, ∀ e p n, numberedEval u p (Nat.pair e n) = E e p n
  universal : ∀ d, ∃ e, ∀ p n, E e p n = numberedEval d p n

theorem toCanonical {E : ℕ → Bits → ℕ → Part ℕ} (h : EffectiveEnumeration E) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e p n, numberedEval (t e) p n = E e p n := by
  obtain ⟨u,hu⟩ := h.evaluator
  exact ⟨specializationIndex u,
    specializationIndex_computable.comp (Computable.const u) Computable.id,
    fun e p n => (specializationIndex_eval u e p n).trans (hu e p n)⟩

/-- Effective search computes the inverse of a computable numerical bijection. -/
theorem computable_inverse (f : ℕ ≃ ℕ) (hf : Computable f) : Computable f.symm := by
  have htest : ComputablePred (fun p : ℕ × ℕ => f p.2 = p.1) := by
    apply computablePred_iff_computable_decide.mpr
    exact (show PrimrecPred (fun q : ℕ × ℕ => q.1 = q.2) from Primrec.eq).computablePred.decide.comp
      (Computable.pair (hf.comp Computable.snd) Computable.fst)
  refine (Computable.find (P := fun x n => f n = x) htest f.surjective).of_eq (fun x => ?_)
  exact f.injective ((Nat.find_spec (f.surjective x)).trans (f.apply_symm_apply x).symm)

def namePermutation (b : ℕ × ℕ ≃ ℕ) : ℕ ≃ ℕ := Nat.pairEquiv.symm.trans b

theorem namePermutation_computable (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) :
    Computable (namePermutation b) := hb.comp Computable.unpair

/-- Coordinate digits use the supplied pairing. -/
def decodeName (b : ℕ × ℕ ≃ ℕ) (p : Bits) : Point := fun n =>
  ⟨Real.ofDigits (fun j => p (b (n,j))), Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

theorem decodeName_canonical (b : ℕ × ℕ ≃ ℕ) (p : Bits) :
    rho (p ∘ namePermutation b) = decodeName b p := by
  funext n
  apply Subtype.ext
  simp [rho, decodeName, Function.comp_def, namePermutation, Nat.pairEquiv, Nat.unpair_pair]

theorem decodeName_inverse (b : ℕ × ℕ ≃ ℕ) (p : Bits) :
    decodeName b (p ∘ (namePermutation b).symm) = rho p := by
  rw [← decodeName_canonical]
  congr 1
  funext i
  simp

private theorem mapId (x : Part ℕ) : x.map id = x := Part.map_id' (fun _ => rfl) x

/-- One program, independent of the point, its name, and the simulated index.
The pairing for the input may differ from the pairing used to read a name. -/
theorem unanimity {E : ℕ → Bits → ℕ → Part ℕ} (hE : EffectiveEnumeration E)
    (b input : ℕ × ℕ ≃ ℕ) (hb : Computable b) (hi : Computable input) :
    ∃ d : ℕ, ∀ z : Point, ∀ p : Bits, decodeName b p = z → ∀ e n m : ℕ,
      m ∈ E d p (input (e,n)) ↔ ∀ q : Bits, decodeName b q = z → m ∈ E e q n := by
  let π := namePermutation b
  have hp : Computable π := namePermutation_computable b hb
  obtain ⟨t,ht,te⟩ := toCanonical hE
  obtain ⟨v,hv,ve⟩ := compiler (input := id) (query := π.symm) (output := id)
    Computable.id (computable_inverse π hp) Computable.id
  let nt (e : ℕ) := v (t e)
  have translated e q n : numberedEval (nt e) q n = E e (q ∘ π.symm) n := by
    simpa [nt, te, mapId] using ve (t e) q n
  have idec : Computable input.symm := by
    let v := namePermutation input
    have iv := computable_inverse v (namePermutation_computable input hi)
    exact (Computable.unpair.comp iv).of_eq (fun k => by
      simp [v, namePermutation, Nat.pairEquiv, Function.uncurry_def])
  let arg (x : ℕ) := Nat.pair (nt (input.symm x).1) (input.symm x).2
  have harg : Computable arg := Primrec₂.natPair.to_comp.comp
    ((hv.comp ht).comp (Computable.fst.comp idec)) (Computable.snd.comp idec)
  obtain ⟨v',_,ve'⟩ := compiler harg hp (output := id) Computable.id
  obtain ⟨d,hd⟩ := hE.universal (v' Unanimity.unanimityIndex)
  refine ⟨d, ?_⟩
  intro z p hz e n m
  rw [hd, ve']
  simp only [arg, Equiv.symm_apply_apply, mapId]
  have hrep : p ∘ π ∈ representations z := (decodeName_canonical b p).trans hz
  rw [Unanimity.unanimityIndex_graph z (p ∘ π) hrep]
  constructor
  · intro h q hq
    have qr : q ∘ π ∈ representations z := (decodeName_canonical b q).trans hq
    have hh := h (q ∘ π) qr
    rw [translated] at hh
    simpa [Function.comp_def] using hh
  · intro h q hq
    rw [translated]
    exact h _ ((decodeName_inverse b q).trans hq)

end CategoricalEssentialIncompleteness.V46.Miller.Coding
