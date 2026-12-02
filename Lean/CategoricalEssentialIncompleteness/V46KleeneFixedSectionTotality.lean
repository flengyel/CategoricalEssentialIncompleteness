/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumberingRepresentationObstruction

/-! # Numeralwise agreement and the total program sections of Lemma 6.1

An internally bounded consistency restriction preserves every standard
computation. A PA-proof of a total fixed-index section for its graph would
already prove coverage, which entails consistency of PA.
-/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46

namespace CategoricalEssentialIncompleteness.V46.NumberingRepresentationObstruction

def sectionTotal (G : 𝚺₁.Semisentence 3) (i : ℕ) : ArithmeticSentence :=
  “∀ x, ∃! y, !G.val !!(i) x y”

def numeralTest (K : 𝚺₀.Semisentence 3) (e x q : ℕ) : 𝚺₀.Semisentence 0 :=
  .mkSigma “!K.val !!(e) !!(x) !!(q)”

def numeralRejection (K : 𝚺₀.Semisentence 3) (e x q : ℕ) : 𝚺₀.Semisentence 0 :=
  .mkSigma “¬!K.val !!(e) !!(x) !!(q)”

/-- Binumeration as used in Montagna's Note 1, at each triple of numerals. -/
def binumerates (R K : 𝚺₀.Semisentence 3) : Prop :=
  ∀ e x q : ℕ, (K.val.Evalb ![e,x,q] → 𝗣𝗔 ⊢ (numeralTest R e x q).val) ∧
    (¬ K.val.Evalb ![e,x,q] → 𝗣𝗔 ⊢ (numeralRejection R e x q).val)

theorem restricted_binumerates (K : 𝚺₀.Semisentence 3) : binumerates (restrictedTest K) K := by
  intro e x q
  constructor
  · intro h
    apply sigma_one_completeness (numeralTest (restrictedTest K) e x q).sigma_prop.of_zero
    simpa [models_iff, numeralTest, numeral_eq_natCast_app, natCast_nat] using
      (standard_test K e x q).mpr h
  · intro h
    apply sigma_one_completeness (numeralRejection (restrictedTest K) e x q).sigma_prop.of_zero
    simpa [models_iff, numeralRejection, numeral_eq_natCast_app, natCast_nat] using
      (fun hR => h ((standard_test K e x q).mp hR))

theorem no_fixed_total_section (K : 𝚺₀.Semisentence 3) (U : Graph) (i : ℕ) :
    𝗣𝗔 ⊬ sectionTotal (KleeneComputation.graph (restrictedTest K) U) i := by
  intro h
  apply coverage_unprovable K U
  let G := KleeneComputation.graph (restrictedTest K) U
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have htotal : ∀ x : M, ∃! y : M, G.val.Evalb ![(i : M),x,y] := by
    have ht := consequence_iff.mp (Theory.Proof.sound h) M hM
    simpa [models_iff, sectionTotal, G, numeral_eq_natCast_app] using ht
  have cover : ∀ x : M, ∃ e y : M, G.val.Evalb ![e,x,y] := by
    intro x
    obtain ⟨y, hy, _⟩ := htotal x
    exact ⟨(i : M), y, hy⟩
  simpa [models_iff, coverage, G] using cover

theorem exists_binumeration_without_total_section (K : 𝚺₀.Semisentence 3) (U : 𝚺₀.Semisentence 2) :
    ∃ R : 𝚺₀.Semisentence 3, binumerates R K ∧
      ∀ i : ℕ, 𝗣𝗔 ⊬ sectionTotal (KleeneComputation.graph R (.mkSigma U.val U.sigma_prop.of_zero)) i :=
  ⟨restrictedTest K, restricted_binumerates K, no_fixed_total_section K _⟩


end CategoricalEssentialIncompleteness.V46.NumberingRepresentationObstruction
