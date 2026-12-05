/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingUnanimity

/-! # Translation between oracle-program enumerations

For the oracle computations of §9, changing names and translating indices preserves
computations on every name of a point, including the diagonal computations.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleProgram

/-- Relativized acceptability supplies effective specialization with one index
working uniformly for every oracle. -/
structure AcceptableEnumeration (E : ℕ → Bits → ℕ → Part ℕ) : Prop
    extends EffectiveEnumeration E where
  parameter : ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧
    ∀ d x p n, E (s d x) p n = E d p (Nat.pair x n)

theorem fromCanonical {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e p n, E (t e) p n = numberedEval e p n := by
  obtain ⟨u,hu⟩ := h.universal (Encodable.encode universalCode)
  obtain ⟨s,hs,hsp⟩ := h.parameter
  refine ⟨s u, hs.comp (Computable.const u) Computable.id, ?_⟩
  intro e p n
  rw [hsp, hu, numberedEval_encode]
  have hx := universalCode_eval (Denumerable.ofNat Code e) p n
  simpa only [Denumerable.encode_ofNat, numberedEval] using hx

theorem name_nonempty (b : ℕ × ℕ ≃ ℕ) (a : Point) : ∃ p : Bits, decodeName b p = a := by
  obtain ⟨p,hp⟩ := representations_nonempty a
  exact ⟨_, (decodeName_inverse b p).trans hp⟩

/-- A computable translation sends programs in the given effective enumeration
to programs in the canonical enumeration, accounting for the change of oracle coding. -/
theorem atCanonicalNames {E : ℕ → Bits → ℕ → Part ℕ} (h : EffectiveEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e p n,
      numberedEval (t e) p n = E e (p ∘ (namePermutation b).symm) n := by
  obtain ⟨t,ht,te⟩ := toCanonical h
  obtain ⟨v,hv,ve⟩ := compiler (input := id) (output := id) Computable.id
    (computable_inverse _ (namePermutation_computable b hb)) Computable.id
  refine ⟨v ∘ t, hv.comp ht, fun e p n => ?_⟩
  simp only [Function.comp_apply, ve, te, id_eq, Part.map_id' (f := id) (fun _ => rfl)]

/-- The reverse reindexing uses acceptability. -/
theorem atForeignNames {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e p n,
      E (t e) p n = numberedEval e (p ∘ namePermutation b) n := by
  obtain ⟨t,ht,te⟩ := fromCanonical h
  obtain ⟨v,hv,ve⟩ := compiler (input := id) (output := id) Computable.id
    (namePermutation_computable b hb) Computable.id
  refine ⟨t ∘ v, ht.comp hv, fun e p n => ?_⟩
  simp only [Function.comp_apply, ve, te, id_eq, Part.map_id' (f := id) (fun _ => rfl)]

/-- The successful output is preserved on the *diagonal*, where changing the
index alone changes the input. A constant-input section makes the second
argument insensitive to the new diagonal index. -/
theorem diagonal {E : ℕ → Bits → ℕ → Part ℕ} (h : EffectiveEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ a e m, m ∈ Unanimity.tau a (t e) (t e) ↔
      ∀ p : Bits, decodeName b p = a → m ∈ E e p e := by
  obtain ⟨u,hu⟩ := h.evaluator
  let input (x : ℕ) := Nat.pair (Nat.unpair x).1 (Nat.unpair x).1
  have hi : Computable input := Primrec₂.natPair.to_comp.comp
    (Computable.fst.comp Computable.unpair) (Computable.fst.comp Computable.unpair)
  obtain ⟨v,_,ve⟩ := compiler hi (computable_inverse _ (namePermutation_computable b hb))
    (output := id) Computable.id
  let t := specializationIndex (v u)
  have ts e p n : numberedEval (t e) p n = E e (p ∘ (namePermutation b).symm) e := by
    simp only [t, specializationIndex_eval, ve, input, Nat.unpair_pair, hu,
      Part.map_id' (f := id) (fun _ => rfl)]
  refine ⟨t, specializationIndex_computable.comp (Computable.const _) Computable.id, ?_⟩
  intro a e m
  rw [Unanimity.tau_graph]
  constructor
  · intro hall p hp
    have hm := hall (p ∘ namePermutation b) ((decodeName_canonical b p).trans hp)
    rw [ts] at hm
    simpa [Function.comp_def] using hm
  · intro hall p hp
    rw [ts]
    exact hall _ ((decodeName_inverse b p).trans hp)

end CategoricalEssentialIncompleteness.V46.Miller.Coding
