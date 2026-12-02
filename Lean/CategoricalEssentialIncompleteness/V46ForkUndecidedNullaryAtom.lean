/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkUndecidedAtoms
public import CategoricalEssentialIncompleteness.V46ForkFirstOrderApplication

/-! # A first-order endpoint extension leaves a nullary atom undecided

Proposition 10.8 pulls endpoint provability back along the propositional
embedding. On atoms this embedding is the nullary relation constructor
of the first-order sentence object.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.ForkFirstOrderApplication
open ForkFirstOrderErasure ForkEndpointSentences
open NumericalTuples (Point Tuple)

def endpointLabel (i : Bool) (k : ℕ) : Point (labels.obj (node i)) :=
  ⟨k, by cases i <;> exact Set.mem_univ _⟩

theorem embedded_atom (i : Bool) (k : ℕ) :
    embedded i (ForkSyntax.atomCode k) =
      ((NullaryInterpretation.atomSentence firstOrder).app (node i)).toFun (endpointLabel i k) := by
  have ha : (atom.app (node i)).toFun (endpointLabel i k) = propPoint i (ForkSyntax.atomCode k) := by
    apply Subtype.ext
    have h := ForkDerivation.component_map_mem (node i) ForkDerivation.atom (endpointLabel i k)
    cases i <;> exact (ForkSyntax.mem_natArrow ForkSyntax.atomCode ForkSyntax.atomCode_computable k _).mp h
  have h := NatTrans.congr_app ForkPropositionalEmbedding.atom (node i)
  exact (congrArg (ForkPropositionalEmbedding.embedding.app (node i)).toFun ha.symm).trans
    (congrArg (fun f => f.toFun (endpointLabel i k)) h)

variable (i : Bool) (Γ : Set (Tuple (carrier i).dimension)) (hΓ : REPred (· ∈ Γ))

/-- At either endpoint the witness is the atom on a specified natural-number label. -/
theorem endpoint_undecided_nullary_atom (he : theorems i ⊆ closureSet i Γ hΓ)
    (hc : ∀ x ∈ closureSet i Γ hΓ, (neg i).toFun x ∉ closureSet i Γ hΓ) :
    ∃ k : ℕ, let φ := ((NullaryInterpretation.atomSentence firstOrder).app (node i)).toFun
              (endpointLabel i k)
            φ ∉ closureSet i Γ hΓ ∧ (neg i).toFun φ ∉ closureSet i Γ hΓ := by
  let c := localConclusion i Γ hΓ
  let P : Set ℕ := (embeddedCode i) ⁻¹' codes c
  have hp : REPred (· ∈ P) := (closure_codes_re i Γ hΓ).comp (embeddedCode_computable i)
  let t : Idem EffectiveFork.natCarrier :=
    EnumerableCarriers.relativeIdem P hp (fun _ _ => Set.mem_univ _)
  have hs : EnumerableCarriers.support t = P := EnumerableCarriers.support_relativeIdem _ _ _
  have ht : ForkSyntax.endpointTheory i ForkSyntax.categoricalTheory ≤ t := by
    apply (EnumerableCarriers.support_le_iff _ _).mpr
    rw [hs]
    exact fun k hk => (mem_codes c _).mpr (he (old_theorem i k hk))
  have hd : t ⊓ Idem.pull (ForkSyntax.natArrow ForkSyntax.negCode ForkSyntax.negCode_computable) t = ⊥ := by
    apply EnumerableCarriers.support_injective
    ext k
    simp only [EnumerableCarriers.support_inf, EnumerableCarriers.support_pull,
      EnumerableCarriers.support_bot, hs, Set.mem_inter_iff, Set.mem_ofPred_eq,
      ForkSyntax.mem_natArrow, exists_eq_left, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hy, hn⟩
    have negproof := (mem_codes c (embedded i (ForkSyntax.negCode k))).mp hn
    rw [embedded_neg] at negproof
    exact hc _ ((mem_codes c _).mp hy) negproof
  obtain ⟨k, hy, hn⟩ := ForkSyntax.endpoint_undecided_atom i t ht hd
  rw [hs] at hy hn
  refine ⟨k, ?_⟩
  dsimp only
  rw [← embedded_atom]
  exact ⟨fun h => hy ((mem_codes c _).mpr h), fun h => hn
    ((mem_codes c _).mpr ((embedded_neg i (ForkSyntax.atomCode k)).symm ▸ h))⟩

end CategoricalEssentialIncompleteness.V46.ForkFirstOrderApplication
