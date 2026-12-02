/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingTheorem

/-! # An undecided strict bound at a half-valued coordinate

The final paragraph of the proof of Theorem 9.7 pulls both decision domains
back to the natural numbers. A number outside their union belongs to neither
strict cut.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
attribute [instance 2000] Uniform.nativeRestriction
open TheoryDomainApplication CutInseparability.SourceSplit

theorem exists_undecided_bound_of_cuts (a : Point)
    (cuts : Inseparable (CutDigits.lowerIdem a) (CutDigits.upperIdem a))
    (Γ : Set ℕ) (hΓ : Uniform.Enumerable (Uniform.Family.ofPoint a) (· ∈ Γ))
    (hext : RealClosedBounds.Extends a Γ) (hc : Consistent Γ) :
    ∃ n : ℕ, (a n : ℝ) = 1 / 2 ∧ ¬ RealClosedBounds.Proof Γ (OrderedFieldSyntax.thetaSentence n) ∧
      ¬ RealClosedBounds.Proof Γ (.neg (OrderedFieldSyntax.thetaSentence n)) := by
  let t := theoremIdem a Γ hΓ
  let p := Idem.pull (theta a) t
  let q := Idem.pull (theta a) (Idem.pull (negation a) t)
  have hd : p ⊓ q = ⊥ := by
    change Idem.pull (theta a) _ ⊓ Idem.pull (theta a) _ = _
    rw [← Idem.pull_inf, consistency_disjoint a Γ hΓ hc, Idem.pull_bot]
  have hole : ∃ n : ℕ, n ∉ support a p ∧ n ∉ support a q := by
    by_contra! all
    have covers : (⊤ : Idem (N a)) ≤ p ⊔ q := by
      apply (support_le_iff a _ _).mpr
      rw [support_sup]
      intro n _
      by_cases hn : n ∈ support a p
      · exact Or.inl hn
      · exact Or.inr (all n hn)
    exact (map_inseparable a cuts).no_separator ⟨p, q, ⟨hd, top_unique covers⟩,
      lower_bound a Γ hΓ hext, upper_bound a Γ hΓ hext⟩
  obtain ⟨n, hp, hq⟩ := hole
  have pos := fun proof => hp (theta_proof_mem a Γ hΓ n proof)
  have neg := fun proof => hq (theta_refutation_mem a Γ hΓ n proof)
  exact ⟨n, le_antisymm (le_of_not_gt (fun hr => neg (RealClosedBounds.upper_cut_gamma_negtheta a Γ hext n hr)))
    (le_of_not_gt (fun hl => pos (RealClosedBounds.lower_cut_gamma_theta a Γ hext n hl))), pos, neg⟩

theorem exists_undecided_bound {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (q : ℕ → ℚ) (onto : Function.Surjective q)
    (hq : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, Rationals.q (f n) = q n)
    (a : Point) (ha : MillerAt E b q a) (Γ : Set ℕ)
    (hΓ : ∃ e, ∀ p : Bits, decodeName b p = a → ∀ n, n ∈ Γ ↔ (E e p n).Dom)
    (hext : RealClosedBounds.Extends a Γ) (hc : Consistent Γ) :
    ∃ n : ℕ, (a n : ℝ) = 1 / 2 ∧ ¬ RealClosedBounds.Proof Γ (OrderedFieldSyntax.thetaSentence n) ∧
      ¬ RealClosedBounds.Proof Γ (.neg (OrderedFieldSyntax.thetaSentence n)) :=
  exists_undecided_bound_of_cuts a (cuts_inseparable h b hb q onto hq a ha) Γ
    ((enumerable_iff h b hb a Γ).mpr hΓ) hext hc

end CategoricalEssentialIncompleteness.V46.Miller.Coding
