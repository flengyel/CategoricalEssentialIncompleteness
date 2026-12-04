/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalSignedTheory
public import CategoricalEssentialIncompleteness.V46KleeneQuotientIdempotents
public import CategoricalEssentialIncompleteness.V46StandardSeparabilityCounterexample

/-! # The guarded diagonal predicates of Proposition D.3

Adjoining the sentence asserting the existence of a PA proof of falsity
makes the guard true. The quotient then sends the two guarded predicates to
the domains of the equational diagonal in the extension.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.EquationalStandardSeparability
open SyntacticPredicates StandardSeparability EquationalSignedTheory
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds

/-- PA with the sentence asserting that a PA proof of falsity exists. -/
abbrev proofExtension : ArithmeticTheory := insert proofExists.val 𝗣𝗔

instance : 𝗣𝗔 ⪯ proofExtension := WeakerThan.ofSubset (Set.subset_insert _ _)

theorem extension_consistent (hPA : Entailment.Consistent 𝗣𝗔) : Entailment.Consistent proofExtension := by
  letI : Entailment.Consistent 𝗣𝗔 := hPA
  apply Entailment.Consistent.of_unprovable (φ := (⊥ : ArithmeticSentence))
  intro h
  have implication : 𝗣𝗔 ⊢ proofExists.val 🡒 ⊥ := deduction! h
  apply consistent_unprovable 𝗣𝗔
  cl_prover [implication, nonproof_iff_consistency]

local notation "Q" => SyntacticExtension.rangeFunctor 𝗣𝗔 proofExtension
local notation "G" => OriginalTrace.graph

theorem quotient_guard : (Q).mapIdem (predicateIdem 𝗣𝗔 guard) = ⊤ := by
  refine (map_predicate 𝗣𝗔 proofExtension StandardSeparability.guard).trans
    (predicate_top proofExtension StandardSeparability.guard ?_)
  intro M _ _ x
  have h : M↓[ℒₒᵣ] ⊧ proofExists.val := models_of_mem (T := proofExtension) (Set.mem_insert _ _)
  simpa [models_iff, StandardSeparability.proofExists, StandardSeparability.guard] using h

/-- In the quotient, adjoining the guard to a predicate leaves its idempotent unchanged. -/
theorem quotient_conjunction (C : Carrier) :
    (Q).mapIdem (predicateIdem 𝗣𝗔 (conjunction guard C)) = predicateIdem proofExtension C := by
  rw [conjunction_idem, (Q).map_inf, quotient_guard, top_inf_eq, map_predicate]

/-- The restriction idempotent of a predicate on the printed number object. -/
def predicate (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] (C : Carrier) : Idem (ProgramClasses.number T) :=
  (ProgramClasses.idempotentOrder T (ProgramClasses.number T)).symm (predicateIdem T C)

theorem quotient_predicate (C : Carrier) :
    ProgramClasses.extensionIdempotent 𝗣𝗔 proofExtension (predicate 𝗣𝗔 (conjunction guard C)) =
      predicate proofExtension C := by
  let X := ProgramClasses.number 𝗣𝗔
  apply (ProgramClasses.idempotentOrder proofExtension X).injective
  refine (ProgramClasses.image_idempotent 𝗣𝗔 proofExtension X _).trans ?_
  simp only [X, predicate, OrderIso.apply_symm_apply]
  exact quotient_conjunction C

/-- The two quotient predicates are the images of the even and odd domains
of the evaluator used in §8. -/
theorem quotient_diagonal (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) :
    (Q).mapIdem evenDomain = predicateIdem proofExtension (alpha G d) ∧
    (Q).mapIdem oddDomain = predicateIdem proofExtension (beta G d) := by
  rw [← predicate_even G OriginalTrace.agreement_PA d hd, ← predicate_odd G OriginalTrace.agreement_PA d hd]
  exact ⟨map_predicate _ _ _, map_predicate _ _ _⟩

theorem guarded_diagonal (hPA : Entailment.Consistent 𝗣𝗔) (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) :
    let C := conjunction guard (alpha G d)
    let D := conjunction guard (beta G d)
    (𝗣𝗔 ⊢ StandardSeparability.disjointSentence C D) ∧
      (∀ n : ℕ, ¬ C.val.Evalb ![n]) ∧ (∀ n : ℕ, ¬ D.val.Evalb ![n]) ∧
      Inseparable (predicateIdem 𝗣𝗔 C) (predicateIdem 𝗣𝗔 D) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply complete.{0} 𝗣𝗔
    intro M _ _
    simp only [models_iff, StandardSeparability.disjointSentence, Semiformula.eval_all,
      LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.and_eq, conjunction_eval]
    intro x hx
    exact output_disjoint G d (ArithmeticWordSelector.functional_PA G OriginalTrace.agreement_PA) x
      ⟨hx.1.2, hx.2.2⟩
  · intro n hn
    exact guard_nat n ((conjunction_eval _ _ n).mp hn).1
  · intro n hn
    exact guard_nat n ((conjunction_eval _ _ n).mp hn).1
  · rw [conjunction_idem, conjunction_idem, predicate_even G OriginalTrace.agreement_PA d hd,
      predicate_odd G OriginalTrace.agreement_PA d hd]
    refine guard_meet_inseparable proofExtension _ _ ?_ quotient_guard ?_
    · exact (SyntacticModel.syntactic_pair_inseparable_v46 𝗣𝗔 hPA SectionMorphism.evaluator
        SectionMorphism.evaluator_isTuring (omegaCoprodIso 𝗣𝗔).symm).disjoint
    · exact SyntacticExtension.extension_arbitrary_pair_inseparable_v46 𝗣𝗔 proofExtension
        (extension_consistent hPA) SectionMorphism.evaluator SectionMorphism.evaluator_isTuring
        (omegaCoprodIso 𝗣𝗔).symm

/-- The guarded predicates of the equational diagonal witness Proposition D.3. -/
theorem standard_separability_counterexample (hPA : Entailment.Consistent 𝗣𝗔) :
    ∃ C D : Carrier, (𝗣𝗔 ⊢ StandardSeparability.disjointSentence C D) ∧
      (∀ n : ℕ, ¬ C.val.Evalb ![n]) ∧ (∀ n : ℕ, ¬ D.val.Evalb ![n]) ∧
      Inseparable (predicate 𝗣𝗔 C) (predicate 𝗣𝗔 D) := by
  obtain ⟨d, _, hd, _, _⟩ := ChosenTrace.independent_assignment G OriginalTrace.agreement_PA
  obtain ⟨hdis, heven, hodd, hinsep⟩ := guarded_diagonal hPA d hd
  refine ⟨conjunction guard (alpha G d), conjunction guard (beta G d), hdis, heven, hodd, ?_⟩
  apply ProgramClasses.inseparable_of_code
  simpa only [predicate, OrderIso.apply_symm_apply] using hinsep

end CategoricalEssentialIncompleteness.V46.EquationalStandardSeparability
