/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalNumericalIncompleteness
public import CategoricalEssentialIncompleteness.V46NamedTheoryObservations

/-! # Numeral instances under inclusion of arithmetic theories

The two observations of a theory are the inputs at which it proves or
refutes the chosen even-output formula. Inclusion of theories acts by the
identity on the number object of Rec.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.EquationalTheoryObservations
open NamedArithmeticSignature SyntacticPredicates ArithmeticWordCodes SyntaxLabelRecords
open KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
open EquationalWordInseparability EquationalNumericalDiagonal EquationalNumericalSentences
open NamedTheoryObservations (Theory)
local notation "G" => OriginalTrace.graph
variable (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d)
local notation "Θ" => ArithmeticWordSentences.thetaWord G d

def words (T : Theory) : Set ℕ := fromPolynomialWord bound '' T.val
def positive (T : Theory) : Set ℕ := (Θ) ⁻¹' words T
def negative (T : Theory) : Set ℕ := (negate ∘ (Θ)) ⁻¹' words T

theorem presentation_words (T : Theory) (A : Carrier) (h : T.val = ArithmeticSentenceInseparability.theoremSet A) :
    words T = theoremCodes A := congrArg (Set.image (fromPolynomialWord bound)) h

theorem word_membership (T : Theory) (ψ : NamedArithmeticSignature.Formula) (closed : ψ.freeVariables = []) :
    word ψ ∈ words T ↔ formulaCode ψ ∈ T.val := by
  obtain ⟨A, _, h⟩ := T.property.1
  rw [presentation_words T A h, h, word_mem_theoremCodes A ψ closed]
  exact (NamedTheoryObservations.theoremSet_iff_finiteDerivation A ψ closed).symm

theorem signed_derivations (T : Theory) (A : Carrier) (h : T.val = ArithmeticSentenceInseparability.theoremSet A) (n : ℕ) :
    (n ∈ positive d T ↔ NamedTheoryObservations.FiniteDerivation A (instanceFormula G d n)) ∧
    (n ∈ negative d T ↔ NamedTheoryObservations.FiniteDerivation A (.neg (instanceFormula G d n))) := by
  change (word (instanceFormula G d n) ∈ words T ↔ _) ∧ (negate (word (instanceFormula G d n)) ∈ words T ↔ _)
  rw [presentation_words T A h, negate_formula]
  exact ⟨word_mem_theoremCodes A (instanceFormula G d n) (instance_word G d n).2,
    word_mem_theoremCodes A (.neg (instanceFormula G d n)) (instance_word G d n).2⟩

theorem enumerable (T : Theory) : REPred (· ∈ positive d T) ∧ REPred (· ∈ negative d T) := by
  obtain ⟨A, _, h⟩ := T.property.1
  have re : REPred (· ∈ words T) := (presentation_words T A h).symm ▸ theoremCodes_enumerable A
  have recTheta := (EquationalWordInseparability.theta_primrec d).to_comp
  exact ⟨REPred.comp recTheta re, REPred.comp (negate_primrec.to_comp.comp recTheta) re⟩

theorem signed_disjoint (T : Theory) : Disjoint (positive d T) (negative d T) := by
  apply Set.disjoint_left.mpr
  intro n hp hn
  let ψ := instanceFormula G d n
  change word ψ ∈ words T at hp
  change negate (word ψ) ∈ words T at hn
  rw [negate_formula] at hn
  have closed := (instance_word G d n).2
  exact T.property.2 ψ closed ⟨(word_membership T ψ closed).mp hp, (word_membership T (.neg ψ) closed).mp hn⟩

theorem pullback_supports (T : Theory) (A : Carrier) (h : T.val = ArithmeticSentenceInseparability.theoremSet A) :
    ClassicalPrograms.splitSupport (Idem.pull (EquationalNumericalSentences.theta d) (theoremIdem A)) = positive d T ∧
    ClassicalPrograms.splitSupport (Idem.pull (EquationalNumericalSentences.theta d) (Idem.pull nu (theoremIdem A))) = negative d T := by
  rw [substitution_support, substitution_support, refutation_support, theorem_support, positive, negative, presentation_words T A h]
  refine ⟨rfl, ?_⟩
  ext n
  change ((Θ) n ∈ SentenceCodes ∧ negate ((Θ) n) ∈ theoremCodes A) ↔ negate ((Θ) n) ∈ theoremCodes A
  exact and_iff_right ((word_mem_sentenceCodes _).mpr (instance_word G d n).2)

theorem signed_bounds (T : Theory) : evenSet d ⊆ positive d T ∧ oddSet d ⊆ negative d T := by
  obtain ⟨A, hA, h⟩ := T.property.1
  obtain ⟨hp, hn⟩ := signed_words d A hA
  unfold positive negative
  rw [presentation_words T A h]
  exact ⟨hp, fun _ hOdd => (hn hOdd).2⟩

theorem observations_mono {T U : Theory} (h : T ≤ U) :
    positive d T ⊆ positive d U ∧ negative d T ⊆ negative d U :=
  ⟨Set.preimage_mono (Set.image_mono h), Set.preimage_mono (Set.image_mono h)⟩

def observedPair (T : Theory) : RecursivePairs.Object where
  carrier := ClassicalPrograms.U
  positive := ClassicalPrograms.supportIdem (positive d T) (enumerable d T).1
  negative := ClassicalPrograms.supportIdem (negative d T) (enumerable d T).2
  disjoint := RecursivePairs.supportIdems_disjoint _ _ _ _ (signed_disjoint d T)

def observationFunctor : Theory ⥤ RecursivePairs.Object where
  obj := observedPair d
  map {T U} f :=
    { map := 𝟙 ClassicalPrograms.U
      total := rst_id _
      positive := by
        change ClassicalPrograms.supportIdem (positive d T) (enumerable d T).1 ≤
          Idem.pull (𝟙 ClassicalPrograms.U) (ClassicalPrograms.supportIdem (positive d U) (enumerable d U).1)
        rw [Idem.pull_id]
        exact ClassicalPrograms.supportIdem_le (enumerable d T).1 (enumerable d U).1
          (observations_mono d (leOfHom f)).1
      negative := by
        change ClassicalPrograms.supportIdem (negative d T) (enumerable d T).2 ≤
          Idem.pull (𝟙 ClassicalPrograms.U) (ClassicalPrograms.supportIdem (negative d U) (enumerable d U).2)
        rw [Idem.pull_id]
        exact ClassicalPrograms.supportIdem_le (enumerable d T).2 (enumerable d U).2
          (observations_mono d (leOfHom f)).2 }
  map_id _ := RecursivePairs.Hom.ext rfl
  map_comp _ _ := RecursivePairs.Hom.ext (Category.id_comp (𝟙 ClassicalPrograms.U)).symm

theorem inclusion_value {T U : Theory} (f : T ⟶ U) : ((observationFunctor d).map f).map = 𝟙 ClassicalPrograms.U := rfl

def diagonalPair : RecursivePairs.Object :=
  ⟨ClassicalPrograms.U, even, odd, EquationalNumericalDiagonal.inseparable.disjoint⟩

include hd in
def diagonalToObservation (T : Theory) : diagonalPair ⟶ observedPair d T where
  map := 𝟙 ClassicalPrograms.U
  total := rst_id _
  positive := by
    change even ≤ Idem.pull (𝟙 ClassicalPrograms.U)
      (ClassicalPrograms.supportIdem (positive d T) (enumerable d T).1)
    rw [Idem.pull_id, ArithmeticApplication.le_supportIdem_iff, even_image d hd, PartialFunctions.support_setIdem]
    exact (signed_bounds d T).1
  negative := by
    change odd ≤ Idem.pull (𝟙 ClassicalPrograms.U)
      (ClassicalPrograms.supportIdem (negative d T) (enumerable d T).2)
    rw [Idem.pull_id, ArithmeticApplication.le_supportIdem_iff, odd_image d hd, PartialFunctions.support_setIdem]
    exact (signed_bounds d T).2

include hd in
theorem recursively_inseparable (T : Theory) : Numerical.RecursivelyInseparable (positive d T) (negative d T) := by
  refine ⟨signed_disjoint d T, ?_⟩
  rintro ⟨C, hC, hp, hn⟩
  obtain ⟨evenBound, oddBound⟩ := signed_bounds d T
  exact (EquationalNumericalDiagonal.recursively_inseparable d hd).2
    ⟨C, hC, evenBound.trans hp, hn.mono_right oddBound⟩

end CategoricalEssentialIncompleteness.V46.EquationalTheoryObservations
