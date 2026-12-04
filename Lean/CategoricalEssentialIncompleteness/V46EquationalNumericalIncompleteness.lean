/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalNumericalSentences

/-! # Numerical incompleteness for the equational diagonal

The theorem and refutation partial identities have the literal arithmetic
words as their supports. Their inverse images under numeral substitution
contain the even and odd diagonal domains, respectively.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.EquationalNumericalSentences
open SyntacticPredicates ArithmeticWordCodes EquationalWordInseparability EquationalNumericalDiagonal
open KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds NumericalArithmetic
local notation "G" => OriginalTrace.graph
variable (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d)
local notation "Θ" => ArithmeticWordSentences.thetaWord G d
local notation "PAx" => Incompleteness.paAxioms

theorem substitution_support (i : Idem S) :
    ClassicalPrograms.splitSupport (Idem.pull (theta d) i) = (Θ) ⁻¹' ClassicalPrograms.splitSupport i := by
  rw [ClassicalPrograms.splitSupport_pull]
  ext n
  change (∃ w, w ∈ ClassicalPrograms.J.map (theta d).hom n ∧ w ∈ ClassicalPrograms.splitSupport i) ↔
    (Θ) n ∈ ClassicalPrograms.splitSupport i
  exact ⟨fun ⟨w, hw, h⟩ => (theta_graph d n w).mp hw ▸ h, fun h => ⟨_, (theta_graph d n _).mpr rfl, h⟩⟩

theorem refutation_support (A : Carrier) :
    ClassicalPrograms.splitSupport (Idem.pull nu (theoremIdem A)) = refutationCodes A := by
  rw [ClassicalPrograms.splitSupport_pull, theorem_support]
  ext s
  change (∃ w, w ∈ ClassicalPrograms.J.map nu.hom s ∧ w ∈ theoremCodes A) ↔
    s ∈ SentenceCodes ∧ negate s ∈ theoremCodes A
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨hs, rfl⟩ := (nu_graph s w).mp hw
    exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    exact ⟨negate s, (nu_graph _ _).mpr ⟨hs, rfl⟩, h⟩

private theorem bound_from_support (i : Idem ClassicalPrograms.parameterObject) (t : Idem S) (E T : Set ℕ)
    (hi : ClassicalPrograms.splitSupport i = E) (ht : ClassicalPrograms.splitSupport t = T)
    (bound : E ⊆ (Θ) ⁻¹' T) : i ≤ Idem.pull (theta d) t := by
  apply (ClassicalPrograms.splitSupport_le_iff i (Idem.pull (theta d) t)).mpr
  rw [hi, substitution_support d t, ht]
  exact bound

include hd in
private theorem signed_domain_bounds (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A) :
    includedEven ≤ Idem.pull (theta d) (theoremIdem A) ∧
      includedOdd ≤ Idem.pull (theta d) (Idem.pull nu (theoremIdem A)) := by
  obtain ⟨hp, hn⟩ := signed_words d A hA
  exact ⟨bound_from_support d includedEven (theoremIdem A) (evenSet d) (theoremCodes A)
      (even_support d hd) (theorem_support A) hp,
    bound_from_support d includedOdd (Idem.pull nu (theoremIdem A)) (oddSet d) (refutationCodes A)
      (odd_support d hd) (refutation_support A) hn⟩

include hd in
theorem domain_inclusions (A : Carrier) (hA : ContainsPA A) :
    includedEven ≤ Idem.pull (theta d) (theoremIdem PAx) ∧
    includedOdd ≤ Idem.pull (theta d) (Idem.pull nu (theoremIdem PAx)) ∧
    theoremIdem PAx ≤ theoremIdem A := by
  obtain ⟨hp, hn⟩ := signed_domain_bounds d hd PAx (extendsPA PAx Incompleteness.pa_containsPA)
  exact ⟨hp, hn, pa_theorems_le A hA⟩

theorem theorem_refutation_disjoint (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system A)) :
    theoremIdem A ⊓ Idem.pull nu (theoremIdem A) = ⊥ := by
  apply ClassicalPrograms.splitSupport_injective
  rw [ClassicalPrograms.splitSupport_inf, ClassicalPrograms.splitSupport_bot, refutation_support, theorem_support]
  exact Set.disjoint_iff_inter_eq_empty.mp (EquationalWordInseparability.disjoint A hA hc)

include hd in
theorem categorical_incompleteness (A : Carrier) (hA : ContainsPA A)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system A)) :
    Inseparable (theoremIdem A) (Idem.pull nu (theoremIdem A)) ∧
      theoremIdem A ⊔ Idem.pull nu (theoremIdem A) ≠ ⊤ := by
  obtain ⟨hp, hn, ht⟩ := domain_inclusions d hd A hA
  exact domain_incompleteness included_inseparable (theta d) (theta_total d) nu nu_total
    (theoremIdem PAx) hp hn (theoremIdem A) ht (theorem_refutation_disjoint A (extendsPA A hA) hc)

end CategoricalEssentialIncompleteness.V46.EquationalNumericalSentences
