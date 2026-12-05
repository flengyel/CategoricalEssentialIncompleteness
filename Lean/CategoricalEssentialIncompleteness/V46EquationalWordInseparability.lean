/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalArithmeticComparison
public import CategoricalEssentialIncompleteness.V46ArithmeticWordTheoremCodes

/-! # Theorem and refutation codes of a consistent arithmetic theory

Substitution into the even-output formula of Lemma 8.1 sends the two
equational diagonal sets into the theorem and refutation words. A recursive
separator would pull back to a recursive separator of the diagonal sets.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.CoprodStruct
open FailureOfComposition FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions
namespace CategoricalEssentialIncompleteness.V46.EquationalWordInseparability
open NamedArithmeticSignature SyntacticPredicates ArithmeticWordCodes
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
local notation "G" => OriginalTrace.graph

def refutationCodes (A : Carrier) : Set ℕ :=
  SentenceCodes ∩ negate ⁻¹' theoremCodes A

theorem refutationCodes_enumerable (A : Carrier) : REPred (· ∈ refutationCodes A) :=
  sentenceCodes_computable.to_re.and (REPred.comp negate_primrec.to_comp (theoremCodes_enumerable A))

theorem disjoint (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system A)) :
    Disjoint (theoremCodes A) (refutationCodes A) := by
  apply Set.disjoint_left.mpr
  intro w hp hn
  obtain ⟨ψ, closed, rfl⟩ := (mem_sentenceCodes_iff w).mp hn.1
  have negative := hn.2
  change negate (word ψ) ∈ theoremCodes A at negative
  rw [negate_formula] at negative
  have noBoth := NamedGammaEvidenceSoundness.standard_sentence_evidence_disjoint A hA hc (formulaCode ψ)
    ((ArithmeticIndexedPAEnumeration.sentence_formulaCode ψ).mpr closed)
  rw [NamedArithmeticProofSearch.negationWord_formulaCode] at noBoth
  exact noBoth ⟨(word_theorem_iff A ψ closed).mp hp, (word_theorem_iff A (.neg ψ) closed).mp negative⟩

variable (d : ℕ)
abbrev evenSet : Set ℕ := {n | (alpha G d).val.Evalb ![n]}
abbrev oddSet : Set ℕ := {n | (beta G d).val.Evalb ![n]}
local notation "Θ" => ArithmeticWordSentences.thetaWord G d

theorem theta_primrec : Primrec (Θ) := by
  have h : (Θ) = SyntaxLabelRecords.fromPolynomialWord bound ∘ KleeneComputation.DiagonalProofBounds.theta G d := by
    funext n
    rw [Function.comp_apply, (instance_word G d n).1]
    rfl
  rw [h]
  exact (SyntaxLabelRecords.fromWord_primrec bound).comp (KleeneComputation.DiagonalProofBounds.theta_primrec G d)

theorem signed_words (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A) :
    evenSet d ⊆ (Θ) ⁻¹' theoremCodes A ∧ oddSet d ⊆ (Θ) ⁻¹' refutationCodes A := by
  constructor
  · intro n hn
    apply (word_mem_theoremCodes A _ (instance_word G d n).2).mpr
    exact SyntacticNamedHilbert.native_derives _ _ _ _ (positive_derivation G d A hA n hn)
  · intro n hn
    refine ⟨(word_mem_sentenceCodes _).mpr (instance_word G d n).2, ?_⟩
    change negate (word (instanceFormula G d n)) ∈ theoremCodes A
    rw [negate_formula]
    apply (word_mem_theoremCodes A (.neg (instanceFormula G d n)) (instance_word G d n).2).mpr
    exact SyntacticNamedHilbert.native_derives _ _ _ _ (negative_derivation G d
      (ArithmeticWordSelector.functional_PA G OriginalTrace.agreement_PA) A hA n hn)

variable (hd : 𝗣𝗔 ⊢ diagonalSentence G d)

theorem conditional_index (C : Set ℕ) (recursive : ComputablePred (· ∈ C)) :
    let N := omegaObject 𝗣𝗔
    let J := PrintedObjectCoding.comparison 𝗣𝗔
    let F := SyntacticModel.modelRangeFunctor 𝗣𝗔 ℕ
    ∃ (s : PartialFun.of ℕ ⟶ coprod (PartialFun.of ℕ) (PartialFun.of ℕ))
      (ℓ : N ⟶ coprod N N) (e : ℕ),
      OriginalTrace.homEquiv 𝗣𝗔 (J.obj N) (J.obj (coprod N N)) (Quotient.mk _ e) = J.map ℓ ∧
      isTotal s ∧ Idem.pull s (summand0 _ _) = setIdem Cᶜ ∧ Idem.pull s (summand1 _ _) = setIdem C ∧
      F.toFunctor.map ℓ = s ≫ (F.comparison N N).hom := by
  obtain ⟨s, q, ht, h0, h1, lift⟩ := ArithmeticSentenceInseparability.recursive_set_conditional C recursive
  let ℓ := arrowOfIndex 𝗣𝗔 .omega (.coproduct .omega .omega) q
  obtain ⟨e, he⟩ := EquationalArithmeticComparison.program_index ((PrintedObjectCoding.comparison 𝗣𝗔).map ℓ)
  exact ⟨s, ℓ, e, he, ht, h0, h1, lift⟩

private theorem indexed_conditional (C : Set ℕ) (hC : ComputablePred (· ∈ C)) :
    let N := omegaObject 𝗣𝗔
    let F := SyntacticModel.modelRangeFunctor 𝗣𝗔 ℕ
    ∃ (s : PartialFun.of ℕ ⟶ coprod (PartialFun.of ℕ) (PartialFun.of ℕ)) (ℓ : N ⟶ coprod N N),
      Idem.pull s (summand0 _ _) = setIdem Cᶜ ∧ Idem.pull s (summand1 _ _) = setIdem C ∧
      F.toFunctor.map ℓ = s ≫ (F.comparison N N).hom := by
  let N := omegaObject 𝗣𝗔
  let F := SyntacticModel.modelRangeFunctor 𝗣𝗔 ℕ
  let J := PrintedObjectCoding.comparison 𝗣𝗔
  obtain ⟨s, ℓ, e, represents, _, left, right, lift⟩ := conditional_index C hC
  let indexed : N ⟶ coprod N N := J.preimage (X := N) (Y := coprod N N)
    (OriginalTrace.homEquiv 𝗣𝗔 (J.obj N) (J.obj (coprod N N)) (Quotient.mk _ e))
  have hindex : indexed = ℓ := J.map_injective ((J.map_preimage _).trans represents)
  exact ⟨s, indexed, left, right, (congrArg F.toFunctor.map hindex).trans lift⟩

private theorem standard_nonzero : (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map (𝟙 (omegaObject 𝗣𝗔)) ≠ 0 := by
  have hid : (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map (𝟙 (omegaObject 𝗣𝗔)) =
      𝟙 (PartialFun.of ℕ) := (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map_id _
  intro h
  have hz := congrFun (hid.symm.trans h) (0 : ℕ)
  change Part.some (0 : ℕ) = Part.none at hz
  exact Part.notMem_none 0 (hz ▸ Part.mem_some 0)

private theorem no_separator_of_conditional_index
    (τ : PCategoryStruct.nearProd (omegaObject 𝗣𝗔) (omegaObject 𝗣𝗔) ⟶ omegaObject 𝗣𝗔)
    (hτ : RecursionCategory.IsTuringMorphism τ) (E O : Set ℕ)
    (hE : (SyntacticModel.modelRangeFunctor 𝗣𝗔 ℕ).mapIdem (diagonal0 τ (omegaCoprodIso 𝗣𝗔).symm) = setIdem E)
    (hO : (SyntacticModel.modelRangeFunctor 𝗣𝗔 ℕ).mapIdem (diagonal1 τ (omegaCoprodIso 𝗣𝗔).symm) = setIdem O) :
    ¬ ∃ C : Set ℕ, ComputablePred (· ∈ C) ∧ E ⊆ C ∧ Disjoint C O := by
  rintro ⟨C, hC, yes, no⟩
  let F := SyntacticModel.modelRangeFunctor 𝗣𝗔 ℕ
  have complementary : Complementary (setIdem C) (setIdem Cᶜ) := by
    constructor
    · apply support_injective
      rw [support_inf, support_setIdem, support_setIdem, support_bot]
      exact Set.inter_compl_self C
    · apply support_injective
      rw [support_sup, support_setIdem, support_setIdem, support_top]
      exact Set.union_compl_self C
  have even : F.mapIdem (diagonal0 τ (omegaCoprodIso 𝗣𝗔).symm) ≤ setIdem C := by
    rw [hE]
    exact ArithmeticSetModelLaws.setIdem_le (fun _ hn => yes hn)
  have odd : F.mapIdem (diagonal1 τ (omegaCoprodIso 𝗣𝗔).symm) ≤ setIdem Cᶜ := by
    rw [hO]
    exact ArithmeticSetModelLaws.setIdem_le (fun _ hn hc => Set.disjoint_left.mp no hc hn)
  exact no_lifted_complementary_separator F τ hτ (omegaCoprodIso 𝗣𝗔).symm standard_nonzero
    (setIdem C) (setIdem Cᶜ) complementary even odd (indexed_conditional C hC)

include hd in
theorem diagonal_no_separator :
    ¬ ∃ C : Set ℕ, ComputablePred (· ∈ C) ∧ evenSet d ⊆ C ∧ Disjoint C (oddSet d) :=
  no_separator_of_conditional_index SectionMorphism.evaluator SectionMorphism.evaluator_isTuring (evenSet d) (oddSet d)
    (EquationalSignedTheory.model_even G OriginalTrace.agreement_PA d hd ℕ)
    (EquationalSignedTheory.model_odd G OriginalTrace.agreement_PA d hd ℕ)

include hd in
theorem recursively_inseparable (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system A)) :
    Numerical.RecursivelyInseparable (theoremCodes A) (refutationCodes A) := by
  refine ⟨disjoint A hA hc, ?_⟩
  rintro ⟨R, recursive, yes, no⟩
  obtain ⟨even, odd⟩ := signed_words d A hA
  exact diagonal_no_separator d hd ⟨(Θ) ⁻¹' R,
    ArithmeticSentenceInseparability.computable_preimage R recursive (Θ) (theta_primrec d).to_comp,
    fun _ hn => yes (even hn), Set.disjoint_left.mpr (fun n hr hn => Set.disjoint_left.mp no hr (odd hn))⟩

theorem extension_inclusions {A B : Carrier}
    (h : ArithmeticSentenceInseparability.theoremSet A ⊆ ArithmeticSentenceInseparability.theoremSet B) :
    theoremCodes A ⊆ theoremCodes B ∧ refutationCodes A ⊆ refutationCodes B := by
  have hp : theoremCodes A ⊆ theoremCodes B := Set.image_mono h
  exact ⟨hp, fun _ hn => ⟨hn.1, hp hn.2⟩⟩

/-- Parallel enumeration decides theorem membership in a complete consistent extension.
The complement also includes every nonsentence. -/
theorem decidable_of_cover (A : Carrier) (separate : Disjoint (theoremCodes A) (refutationCodes A))
    (cover : SentenceCodes ⊆ theoremCodes A ∪ refutationCodes A) :
    ComputablePred (· ∈ theoremCodes A) := by
  have complement (n : ℕ) : n ∉ SentenceCodes ∨ n ∈ refutationCodes A ↔ n ∉ theoremCodes A := by
    constructor
    · rintro (hs | hn) hp
      · obtain ⟨w, hw, rfl⟩ := hp
        obtain ⟨φ, closed, rfl⟩ := NamedTheoryObservations.theoremSet_sentences A hw
        exact hs ((word_mem_sentenceCodes φ).mpr closed)
      · exact Set.disjoint_left.mp separate hp hn
    · intro hp
      by_cases hs : n ∈ SentenceCodes
      · exact Or.inr ((cover hs).resolve_left hp)
      · exact Or.inl hs
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨theoremCodes_enumerable A,
    REPred.of_eq (sentenceCodes_computable.not.to_re.or (refutationCodes_enumerable A)) complement⟩

include hd in
theorem extension_incomplete (A B : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system A))
    (h : ArithmeticSentenceInseparability.theoremSet A ⊆ ArithmeticSentenceInseparability.theoremSet B)
    (separate : Disjoint (theoremCodes B) (refutationCodes B)) :
    ∃ s ∈ SentenceCodes, s ∉ theoremCodes B ∧ s ∉ refutationCodes B := by
  classical
  by_contra! complete
  have cover : SentenceCodes ⊆ theoremCodes B ∪ refutationCodes B := by
    intro s hs
    by_cases ht : s ∈ theoremCodes B
    · exact Or.inl ht
    · exact Or.inr (complete s hs ht)
  obtain ⟨hp, hn⟩ := extension_inclusions h
  exact (recursively_inseparable d hd A hA hc).2
    ⟨theoremCodes B, decidable_of_cover B separate cover, hp, separate.mono_right hn⟩

end CategoricalEssentialIncompleteness.V46.EquationalWordInseparability
