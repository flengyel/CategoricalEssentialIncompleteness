/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordProvabilityComparison

/-! # The single search program of Theorem 8.6

Both signed tests use the program for the conclusion of Proposition 8.5.
They test the printed word of the numeral substitution and its negation.
Specializing this one search at the original theory index gives the
total sentence morphism and the two independence assertions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.PCategoryStruct
open FailureOfComposition FailureOfComposition.ProofSearch
open FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordSearch
open NamedArithmeticSignature SyntacticPredicates SyntacticLists SyntaxLabelRecords
open KleeneEquational KleeneEquational.PrimeCoordinates
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
open ArithmeticWordProvabilityComparison

variable (G : 𝚺₁.Semisentence 3) (d : ℕ)
local notation "P" => formulaProvability G
local notation "Prov" => ArithmeticWordConclusion.provability G

def index : ℕ := EquationalParameters.program (searchGraph G d (P))

theorem laws (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) : searchLaws G d (P) (index G d) :=
  laws_of_realization G d (P) (index G d) (ChosenTrace.realization G agree _ (searchGraph_functional G d (P)))

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def thetaValue (x : M) : M := fromPolynomialWord bound (NamedArithmeticFixedSubstitution.value (namedAlpha G d) x)

def negation (z : M) : M :=
  ExponentialLists.append z (ExponentialLists.cons ((Constructor.negation (d := bound)).record (0 : M)) 0)

theorem converted_negation (w : M) : fromPolynomialWord bound (NamedArithmeticProofSearch.negationWord M w) =
    negation (fromPolynomialWord bound w) :=
  printed_constructor 𝗣𝗔 variableSymbols functionSymbols relationSymbols bound .negation 0 (fun _ => w)

private def substitutedSentence (x : M) : Obj 𝗣𝗔 M ArithmeticIndexedAxioms.sentencePredicate :=
  ArithmeticLiteralModel.thetaPoint M (namedAlpha G d) (free_variables G d) x

theorem positive_at (e x : M) : (positive G d (P)).val.Evalb ![e,x] ↔ (Prov).val.Evalb ![e,thetaValue G d x] := by
  rw [ArithmeticUniformSearch.positive_eval,formulaProvability_eval]
  exact and_iff_right (substitutedSentence G d x).property

theorem negative_at (e x : M) : (negative G d (P)).val.Evalb ![e,x] ↔
    (Prov).val.Evalb ![e,negation (thetaValue G d x)] := by
  let s := substitutedSentence G d x
  have hs := ((F 𝗣𝗔 M).map ArithmeticLiteralModel.negation s).property
  rw [ArithmeticLiteralModel.negation_value M s] at hs
  rw [ArithmeticUniformSearch.negative_eval, formulaProvability_eval, converted_negation]
  exact and_iff_right hs
theorem domain (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e x : M) :
    (∃ z : M, G.val.Evalb ![((index G d : ℕ) : M),ExponentialPairing.code e x,z]) ↔
      (Prov).val.Evalb ![e,thetaValue G d x] ∨ (Prov).val.Evalb ![e,negation (thetaValue G d x)] :=
  (domain_at G d (P) _ (laws G d agree) e x).trans (or_congr (positive_at G d e x) (negative_at G d e x))

theorem sound (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e x z : M)
    (h : G.val.Evalb ![((index G d : ℕ) : M),ExponentialPairing.code e x,z]) :
    ((Prov).val.Evalb ![e,thetaValue G d x] ∧ z = 2*x+1) ∨
      ((Prov).val.Evalb ![e,negation (thetaValue G d x)] ∧ z = 2*x) := by
  have hr := (ArithmeticUniformSearch.reversedRelation_eval (positive G d (P)) (negative G d (P)) e x z).mp
    (sound_at G d (P) _ (laws G d agree) e x z h)
  rwa [positive_at,negative_at] at hr
end Models

theorem standard_value (x : ℕ) : thetaValue G d x = ArithmeticWordSentences.thetaWord G d x :=
  congrArg (fromPolynomialWord bound) (instance_word G d x).1

private theorem proof_fibers (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) :
    proofFibers (P) (ArithmeticWordSelector.gamma G) := by
  intro e z
  simpa only [natCast_nat] using numeral_iff G agree e (M := ℕ) z

/-- On a consistent numeral fiber, the two coproduct summands detect refutation
and proof of the substituted sentence at every standard argument. -/
theorem consistent_fiber (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e x : ℕ)
    (consistent : Entailment.Consistent (ArithmeticNamedProofConnectives.system (ArithmeticWordSelector.gamma G e))) :
    let s := ArithmeticWordSentences.thetaWord G d x
    (G.val.Evalb ![index G d, ExponentialPairing.code e x, 2 * x] ↔
      (Prov).val.Evalb ![e, ArithmeticWordCodes.negate s]) ∧
    (G.val.Evalb ![index G d, ExponentialPairing.code e x, 2 * x + 1] ↔
      (Prov).val.Evalb ![e, s]) := by
  have extendsPA :=
    ArithmeticIndexedPAEnumeration.fiber_extendsPA (historyIndex (ArithmeticWordSelector.programOnWords G) e)
  have disjoint := fiber_disjoint G d (P) _ (proof_fibers G agree) e extendsPA consistent
  let s := ArithmeticWordSentences.thetaWord G d x
  have row (z : ℕ) : G.val.Evalb ![index G d, ExponentialPairing.code e x, z] ↔
      ((Prov).val.Evalb ![e, s] ∧ z = 2 * x + 1) ∨
        ((Prov).val.Evalb ![e, ArithmeticWordCodes.negate s] ∧ z = 2 * x) := by
    have h := (exact_at G d (P) _ (laws G d agree) e disjoint x z).trans
      (ArithmeticUniformSearch.reversedRelation_eval (positive G d (P)) (negative G d (P)) e x z)
    simpa only [natCast_nat, positive_at, negative_at, standard_value, negation, ArithmeticWordCodes.negate, ArithmeticWordCodes.negationSuffix, s] using h
  have different : 2 * x ≠ 2 * x + 1 := by omega
  constructor
  · refine ⟨?_, fun hn => (row _).mpr (Or.inr ⟨hn, rfl⟩)⟩
    intro h
    rcases (row _).mp h with ⟨_, equal⟩ | ⟨hn, _⟩
    · exact (different equal).elim
    · exact hn
  · refine ⟨?_, fun hp => (row _).mpr (Or.inl ⟨hp, rfl⟩)⟩
    intro h
    rcases (row _).mp h with ⟨hp, _⟩ | ⟨_, equal⟩
    · exact hp
    · exact (different equal.symm).elim

/-- The two summands of the interpreted search at a consistent theory index. -/
theorem interpreted_fiber (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e x : ℕ)
    (consistent : Entailment.Consistent (ArithmeticNamedProofConnectives.system (ArithmeticWordSelector.gamma G e))) :
    let s := ArithmeticWordSentences.thetaWord G d x
    let ℓ := (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map (SectionMorphism.tagged (index G d))
    (Sum.inl x ∈ ℓ (e,x) ↔ (Prov).val.Evalb ![e, ArithmeticWordCodes.negate s]) ∧
      (Sum.inr x ∈ ℓ (e,x) ↔ (Prov).val.Evalb ![e,s]) := by
  let F := SyntacticModel.modelFunctor 𝗣𝗔 ℕ
  let a := index G d
  have relation (z : ℕ) : z ∈ F.map (SectionMorphism.fromPair a) (e,x) ↔
      G.val.Evalb ![a,ExponentialPairing.code e x,z] := by
    refine Iff.trans ?_ (ChosenTrace.agreement_at G agree a (ExponentialPairing.code e x) z).symm
    simpa only [natCast_nat] using ((ArithmeticDiagonalCodes.mem_model_relation ℕ
      (SectionMorphism.fromPair a) (e,x) z).trans (SectionMorphism.fromPair_relation a e x z))
  change (Sum.inl x ∈ F.map (SectionMorphism.tagged a) (e,x) ↔ _) ∧
    (Sum.inr x ∈ F.map (SectionMorphism.tagged a) (e,x) ↔ _)
  rw [SectionMorphism.tagged, F.map_comp]
  simpa only [PartialFunctions.mem_comp, relation, F, PartialSearchLift.mem_parity_decode_inl ℕ,
    PartialSearchLift.mem_parity_decode_inr ℕ, exists_eq_right] using
    consistent_fiber G d agree e x consistent

theorem assignment (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) :
    ArithmeticWordSelector.AssignmentFor G (P) d (index G d) :=
  ArithmeticWordSelector.assignment_for G agree (P) (proof_fibers G agree) d hd _ (laws G d agree)

theorem diagonal_application :
    SectionMorphism.parameter (index G d) ≫ SectionMorphism.parityDiagonal =
      partialPairing (𝟙 (omegaObject 𝗣𝗔)) (SectionMorphism.parameter (index G d)) ≫ SectionMorphism.tagged (index G d) := by
  simpa only [SectionMorphism.parityDiagonal,Category.assoc] using SectionMorphism.diagonal_application (index G d)

theorem exists_assignment (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) :
    ∃ d : ℕ, (𝗣𝗔 ⊢ diagonalSentence G d) ∧ ArithmeticWordSelector.AssignmentFor G (P) d (index G d) := by
  obtain ⟨d,_,hd,_,_⟩ := ChosenTrace.independent_assignment G agree
  exact ⟨d,hd,assignment G d agree hd⟩

theorem at_chosen_diagonal (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G)
    (represents : SectionMorphism.numerical d = diag (omegaObject 𝗣𝗔) ≫ SectionMorphism.evaluator) :
    ArithmeticWordSelector.AssignmentFor G (P) d (index G d) :=
  assignment G d agree ((SectionMorphism.represents_diagonal G agree d).mp represents)

open ArithmeticWordSelector.EffectiveExtension PourElPresentation

/-- The interpretation of the single geometric search supplies the recursive
function of Pour-El's Definition 8 for the fixed inference rules. -/
theorem effective_extensibility (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G)
    (hd : 𝗣𝗔 ⊢ diagonalSentence G d) (b : Sentence) (hb : b ∈ PAAxioms) :
    let q := ArithmeticWordSentences.selector G d (index G d)
    let f := fun e => ArithmeticWordSentences.code (PrintedSentenceMorphism.interpretation.map q
      (PrintedSentenceMorphism.point e))
    Primrec f ∧ (∀ e, f e ∈ ArithmeticWordCodes.SentenceCodes) ∧
      ∀ (W : Set Sentence) (e : ℕ), Enumerates G W e → PourElPresentation.Consistent (PAAxioms ∪ W) [b.val] →
        ∃ s : Sentence, f e = ArithmeticWordCodes.word s.val ∧
          ¬ Derives (PAAxioms ∪ W) [b.val] s.val ∧ ¬ Derives (PAAxioms ∪ W) [b.val] (.neg s.val) := by
  dsimp only
  simp_rw [ArithmeticWordSentences.selector_value]
  exact ⟨selector_primrec G d (index G d),
    fun e => (ArithmeticWordCodes.word_mem_sentenceCodes _).mpr (instance_word G d _).2,
    fun _ _ he hc => independent_extension G agree (assignment G d agree hd) b hb he hc⟩

/-- The total morphism of Theorem 8.6, evaluated at the original
standard theory index. The two exclusions refer to its own output. -/
theorem uniform_independent_sentences (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) :
    ∃ (q : PrintedSentenceMorphism.parameter ⟶ ArithmeticWordSentences.sentence) (d : ℕ),
      SectionMorphism.numerical d = diag (omegaObject 𝗣𝗔) ≫ SectionMorphism.evaluator ∧
      (∀ e : ℕ, ArithmeticWordSentences.code (PrintedSentenceMorphism.interpretation.map q (PrintedSentenceMorphism.point e)) =
        ArithmeticWordSentences.thetaWord G d (EquationalParameters.specialize (index G d) e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (ArithmeticWordSelector.gamma G e)) →
        let z := ArithmeticWordSentences.code (PrintedSentenceMorphism.interpretation.map q (PrintedSentenceMorphism.point e))
        z ∉ ArithmeticWordCodes.theoremCodes (ArithmeticWordSelector.gamma G e) ∧
          ArithmeticWordCodes.negate z ∉ ArithmeticWordCodes.theoremCodes (ArithmeticWordSelector.gamma G e) := by
  obtain ⟨d,hd,h⟩ := exists_assignment G agree
  refine ⟨ArithmeticWordSentences.selector G d (index G d),d,(SectionMorphism.represents_diagonal G agree d).mpr hd,h.2.1,?_⟩
  intro e consistent
  simpa only [ArithmeticWordSentences.selector_value] using h.2.2 e consistent

theorem original_assignment :
    ∃ d : ℕ, (𝗣𝗔 ⊢ diagonalSentence OriginalTrace.graph d) ∧
      ArithmeticWordSelector.AssignmentFor OriginalTrace.graph (formulaProvability OriginalTrace.graph) d
        (index OriginalTrace.graph d) :=
  exists_assignment _ OriginalTrace.agreement_PA

theorem assignment_of_least (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (lawsPA : 𝗣𝗔 ⊢ OriginalTrace.leastPresentationLaws C R) :
    let B := OriginalTrace.presentation C R
    ∃ d : ℕ, (𝗣𝗔 ⊢ diagonalSentence B d) ∧ ArithmeticWordSelector.AssignmentFor B (formulaProvability B) d (index B d) :=
  exists_assignment _ (OriginalTrace.agreement_of_least_presentation C R lawsPA)

end CategoricalEssentialIncompleteness.V46.ArithmeticWordSearch
