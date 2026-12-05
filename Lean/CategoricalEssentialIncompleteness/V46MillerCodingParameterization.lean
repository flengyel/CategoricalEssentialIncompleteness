/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingIndices

/-! # Specialization under a change of pairing

The parameter theorem for §9 gives uniform specialization with any computable
pairing once it holds for the chosen pairing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleProgram

/-- Uniform oracle specialization written with the supplied input pairing. -/
def Parameterizes (E : ℕ → Bits → ℕ → Part ℕ) (b : ℕ × ℕ ≃ ℕ) : Prop :=
  ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧ ∀ d x p n, E (s d x) p n = E d p (b (x,n))

private theorem unpair_computable (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) : Computable b.symm := by
  have iv := computable_inverse _ (namePermutation_computable b hb)
  exact (Computable.unpair.comp iv).of_eq (fun k => by
    simp [namePermutation, Nat.pairEquiv, Function.uncurry_def])

/-- The s-m-n axiom has the same consequences in any recursive input
pairing. Use the given parameter theorem twice after changing the input
of a single universal evaluator. -/
theorem parameterizes_pairing {E : ℕ → Bits → ℕ → Part ℕ} (h : EffectiveEnumeration E)
    (b c : ℕ × ℕ ≃ ℕ) (hb : Computable b) (hc : Computable c)
    (hs : Parameterizes E b) : Parameterizes E c := by
  obtain ⟨u,hu⟩ := h.evaluator
  obtain ⟨s,hs,se⟩ := hs
  let input (z : ℕ) := Nat.pair (b.symm z).1 (c (b.symm (b.symm z).2))
  have ib := unpair_computable b hb
  have hi : Computable input := Primrec₂.natPair.to_comp.comp
    (Computable.fst.comp ib) (hc.comp (ib.comp (Computable.snd.comp ib)))
  obtain ⟨v,_,ve⟩ := compiler hi (query := id) (output := id) Computable.id Computable.id
  obtain ⟨w,hw⟩ := h.universal (v u)
  refine ⟨fun d x => s (s w d) x, hs.comp (hs.comp (Computable.const w) Computable.fst)
    Computable.snd, ?_⟩
  intro d x p n
  simp only [se, hw, ve, input, Equiv.symm_apply_apply, hu, Part.map_id' (f := id) (fun _ => rfl),
    Function.comp_id]

theorem acceptable_of_parameterizes {E : ℕ → Bits → ℕ → Part ℕ} (h : EffectiveEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (hs : Parameterizes E b) : AcceptableEnumeration E :=
  ⟨h, parameterizes_pairing h b Nat.pairEquiv hb Primrec₂.natPair.to_comp hs⟩

end CategoricalEssentialIncompleteness.V46.Miller.Coding
