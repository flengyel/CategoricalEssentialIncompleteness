/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.ArithmeticObservationFunctor
public import CategoricalEssentialIncompleteness.V46EquationalWordInseparability
public import CategoricalEssentialIncompleteness.V46NumericalArithmeticIncompletenessDiagonal
public import CategoricalEssentialIncompleteness.V46NumericalConditionals

/-! # The two diagonal domains of equational evaluation in Rec -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.EquationalNumericalDiagonal
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
open EquationalWordInseparability
local notation "G" => OriginalTrace.graph

def evaluator : PCategoryStruct.nearProd ClassicalPrograms.U ClassicalPrograms.U ⟶ ClassicalPrograms.U :=
  ClassicalPrograms.Q.map SectionMorphism.evaluator

theorem evaluator_isTuring : RecursionCategory.IsTuringMorphism evaluator := by
  intro V f
  obtain ⟨f, hf⟩ := ClassicalPrograms.exists_source f
  obtain ⟨g, hg, he⟩ := SectionMorphism.evaluator_isTuring V.base f
  refine ⟨ClassicalPrograms.Q.map g, ClassicalPrograms.quotientRangeFunctor.map_total g hg, ?_⟩
  simpa [Functor.map_comp, ClassicalPrograms.Q_product, Functor.map_id, ClassicalPrograms.Q_obj_base,
    ClassicalPrograms.Q_product_obj, ClassicalPrograms.U, evaluator, hf] using congrArg (fun k => ClassicalPrograms.Q.map k) he

def even : Idem ClassicalPrograms.U := diagonal0 evaluator ClassicalPrograms.parityIso
def odd : Idem ClassicalPrograms.U := diagonal1 evaluator ClassicalPrograms.parityIso

theorem quotient_even :
    ClassicalPrograms.quotientRangeFunctor.mapIdem EquationalSignedTheory.evenDomain = even := by
  unfold EquationalSignedTheory.evenDomain even diagonal0
  rw [RangeFunctor.map_pull, NumericalArithmetic.Incompleteness.quotient_summand0]
  congr 1
  simp only [Functor.map_comp]
  rfl

theorem quotient_odd :
    ClassicalPrograms.quotientRangeFunctor.mapIdem EquationalSignedTheory.oddDomain = odd := by
  unfold EquationalSignedTheory.oddDomain odd diagonal1
  rw [RangeFunctor.map_pull, NumericalArithmetic.Incompleteness.quotient_summand1]
  congr 1
  simp only [Functor.map_comp]
  rfl

theorem inseparable : Inseparable even odd :=
  source_inseparable_of_complementary_conditionals ClassicalPrograms.inclusionRangeFunctor
    evaluator evaluator_isTuring ClassicalPrograms.parityIso ClassicalPrograms.inclusion_nonzero
    NumericalConditionals.source_conditional

abbrev includedEven : Idem ClassicalPrograms.parameterObject := SplitObject.includedIdem even
abbrev includedOdd : Idem ClassicalPrograms.parameterObject := SplitObject.includedIdem odd

theorem included_inseparable : Inseparable includedEven includedOdd :=
  SplitObject.inclusion_inseparable inseparable

variable (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d)

include hd in
theorem even_image : ClassicalPrograms.inclusionRangeFunctor.mapIdem even = setIdem (evenSet d) := by
  rw [← quotient_even]
  exact EquationalSignedTheory.model_even G OriginalTrace.agreement_PA d hd ℕ

include hd in
theorem odd_image : ClassicalPrograms.inclusionRangeFunctor.mapIdem odd = setIdem (oddSet d) := by
  rw [← quotient_odd]
  exact EquationalSignedTheory.model_odd G OriginalTrace.agreement_PA d hd ℕ

include hd in
/-- A recursive separator and its complement would separate the two diagonal
restriction idempotents in the numerical recursion category. -/
theorem recursively_inseparable : Numerical.RecursivelyInseparable (evenSet d) (oddSet d) := by
  constructor
  · have h := congrArg (fun a : Idem ClassicalPrograms.U =>
      support (ClassicalPrograms.inclusionRangeFunctor.mapIdem a)) inseparable.disjoint
    simp only [RangeFunctor.map_inf, RangeFunctor.map_bot, support_inf, support_bot,
      even_image d hd, odd_image d hd, support_setIdem] at h
    exact Set.disjoint_iff_inter_eq_empty.mpr h
  · rintro ⟨C, hC, he, ho⟩
    apply inseparable.no_separator
    refine ⟨ClassicalPrograms.supportIdem C hC.to_re, ClassicalPrograms.supportIdem Cᶜ hC.not.to_re,
      ArithmeticApplication.recursiveSupport_complementary C hC, ?_, ?_⟩
    · rw [ArithmeticApplication.le_supportIdem_iff, even_image d hd, support_setIdem]
      exact he
    · rw [ArithmeticApplication.le_supportIdem_iff, odd_image d hd, support_setIdem]
      exact fun _ hn hc => Set.disjoint_left.mp ho hc hn

include hd in
theorem even_support : ClassicalPrograms.splitSupport includedEven = evenSet d := by
  change support (ClassicalPrograms.inclusionRangeFunctor.mapIdem even) = _
  rw [even_image d hd, support_setIdem]

include hd in
theorem odd_support : ClassicalPrograms.splitSupport includedOdd = oddSet d := by
  change support (ClassicalPrograms.inclusionRangeFunctor.mapIdem odd) = _
  rw [odd_image d hd, support_setIdem]

end CategoricalEssentialIncompleteness.V46.EquationalNumericalDiagonal
