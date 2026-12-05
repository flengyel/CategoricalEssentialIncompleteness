/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticInternalComparison
public import CategoricalEssentialIncompleteness.V46ArithmeticWordSearch
public import CategoricalEssentialIncompleteness.V46EquationalSignedTheory
public import CategoricalEssentialIncompleteness.V46KleeneOriginalClasses

/-! # Theorem 8.3 for the equational diagonal

For a fixed axiom presentation, the two bounds of Lemma 8.1 follow by
elementary equivalence from the standard proofs of numeral instances.
The lift of Lemma 8.2 then gives a total source morphism whose values
avoid provability and refutability of this same formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory Filter
open FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.EquationalArithmeticComparison
open NamedArithmeticSignature SyntacticPredicates SyntacticLists
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
open ArithmeticLiteralCoordinates
local notation "G" => OriginalTrace.graph
local notation "Ω" => ProgramClasses.number 𝗣𝗔

/-- An axiom presentation on the arithmetic sentence words of §8, read on named formulas. -/
def formulaAxioms (Γ : Carrier) : Carrier :=
  let W := SyntaxLabelRecords.fromWordGraph bound
  .mkSigma “w. ∃ z, !W.val z w ∧ !Γ.val z”

@[simp] theorem formulaAxioms_eval (Γ : Carrier)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (w : M) :
    (formulaAxioms Γ).val.Evalb ![w] ↔ Γ.val.Evalb ![SyntaxLabelRecords.fromPolynomialWord bound w] := by
  simp [formulaAxioms]

theorem formulaAxioms_at (Γ : Carrier) (ψ : NamedArithmeticSignature.Formula) :
    (formulaAxioms Γ).val.Evalb ![formulaCode ψ] ↔ Γ.val.Evalb ![ArithmeticWordCodes.word ψ] :=
  formulaAxioms_eval Γ _

theorem enumerable_axioms (W : Set ℕ) (hW : REPred (· ∈ W)) (ψ : NamedArithmeticSignature.Formula) :
    (formulaAxioms (NamedTheoryObservations.axiomPredicate W)).val.Evalb ![formulaCode ψ] ↔ ArithmeticWordCodes.word ψ ∈ W :=
  (formulaAxioms_at _ ψ).trans (NamedTheoryObservations.axiomPredicate_eval W hW _)

theorem program_index {X Y : PrintedObjectCoding.NormalizedCategory 𝗣𝗔} (f : X ⟶ Y) :
    ∃ e : ℕ, OriginalTrace.homEquiv 𝗣𝗔 X Y (Quotient.mk _ e) = f := by
  let E := OriginalTrace.homEquiv 𝗣𝗔 X Y
  obtain ⟨e, he⟩ := Quotient.exists_rep (E.symm f)
  exact ⟨e, (congrArg E he).trans (E.apply_symm_apply f)⟩

variable (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d)
variable (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
local notation "φ" => namedAlpha G d
local notation "free" => free_variables G d

def writtenMap (q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence) :
    PrintedSentenceMorphism.parameter ⟶ ArithmeticWordSentences.sentence :=
  PrintedSentenceMorphism.comparison.functor.map (X := ArithmeticIndexedAxioms.parameter) (Y := ArithmeticIndexedAxioms.sentence)
    q ≫ ArithmeticWordSentences.writeSentence

theorem writtenMap_value (q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence)
    (n : ℕ) :
    ArithmeticWordSentences.code (PrintedSentenceMorphism.interpretation.map (writtenMap q)
      (PrintedSentenceMorphism.point n)) = SyntaxLabelRecords.fromPolynomialWord bound
      ((PrintedSentenceMorphism.original.map q (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ n)).val.val) := by
  rw [writtenMap, Functor.map_comp_apply, ArithmeticWordSentences.encode_code, PrintedSentenceMorphism.word_at]

theorem writtenTheta_value (ψ : NamedArithmeticSignature.Formula)
    (hψ : ∀ y, y ∈ ψ.freeVariables → y = 0) (n : ℕ) :
    ArithmeticWordSentences.code (PrintedSentenceMorphism.interpretation.map
      (writtenMap (NamedArithmeticLiteralTotal.theta ψ hψ)) (PrintedSentenceMorphism.point n)) =
      SyntaxLabelRecords.fromPolynomialWord bound (NamedArithmeticFixedSubstitution.value ψ n) :=
  (writtenMap_value (NamedArithmeticLiteralTotal.theta ψ hψ) n).trans
    (congrArg (SyntaxLabelRecords.fromPolynomialWord bound)
      (NamedArithmeticLiteralTotal.canonical_value_at ψ hψ ℕ n))

/-- A sentence morphism in the printed coding, with its factorization and its values on numerals. -/
structure WrittenSubstitution (q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence)
    (v : ℕ → ℕ) where
  source : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticWordSentences.object
  source_eq : source = q ≫ ArithmeticWordSentences.encode
  hom : PrintedSentenceMorphism.parameter ⟶ ArithmeticWordSentences.sentence
  normalized : PrintedSentenceMorphism.comparison.functor.map source = hom
  composite : hom = writtenMap q
  value : ∀ n, ArithmeticWordSentences.code
    (PrintedSentenceMorphism.interpretation.map hom (PrintedSentenceMorphism.point n)) = v n

def WrittenSubstitution.ofMap (q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence)
    (v : ℕ → ℕ) (hv : ∀ n, ArithmeticWordSentences.code
      (PrintedSentenceMorphism.interpretation.map (writtenMap q) (PrintedSentenceMorphism.point n)) = v n) :
    WrittenSubstitution q v where
  source := q ≫ ArithmeticWordSentences.encode
  source_eq := rfl
  hom := writtenMap q
  normalized := PrintedSentenceMorphism.comparison.functor.map_comp q ArithmeticWordSentences.encode
  composite := rfl
  value := hv

def WrittenSubstitution.ofFormula (ψ : NamedArithmeticSignature.Formula)
    (hψ : ∀ y, y ∈ ψ.freeVariables → y = 0) (v : ℕ → ℕ)
    (hv : ∀ n, SyntaxLabelRecords.fromPolynomialWord bound (NamedArithmeticFixedSubstitution.value ψ n) = v n) :
    WrittenSubstitution (NamedArithmeticLiteralTotal.theta ψ hψ) v :=
  WrittenSubstitution.ofMap (NamedArithmeticLiteralTotal.theta ψ hψ) v
    (fun n => (writtenTheta_value ψ hψ n).trans (hv n))

opaque diagonalSubstitution (B : 𝚺₁.Semisentence 3) (e : ℕ) :
    WrittenSubstitution (NamedArithmeticLiteralTotal.theta (namedAlpha B e) (free_variables B e))
      (ArithmeticWordSentences.thetaWord B e) :=
  WrittenSubstitution.ofFormula (namedAlpha B e) (free_variables B e) (ArithmeticWordSentences.thetaWord B e)
    (ArithmeticWordSearch.standard_value B e)

abbrev numeralSubstitution : PrintedSentenceMorphism.parameter ⟶ ArithmeticWordSentences.sentence :=
  (diagonalSubstitution G d).hom

theorem numeralSubstitution_composite :
    numeralSubstitution d = writtenMap (NamedArithmeticLiteralTotal.theta (φ) (free)) :=
  (diagonalSubstitution G d).composite

theorem numeralSubstitution_value (n : ℕ) :
    ArithmeticWordSentences.code (PrintedSentenceMorphism.interpretation.map (numeralSubstitution d)
      (PrintedSentenceMorphism.point n)) = ArithmeticWordSentences.thetaWord G d n :=
  (diagonalSubstitution G d).value n

section Models
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [M ≡ₑ[ℒₒᵣ] ℕ]
local notation "F" => SyntacticModel.modelRangeFunctor 𝗣𝗔 M
local notation "θ" => thetaMap M (φ) (free)
local notation "t" => theory M A

include hd hA in
theorem diagonal_bounds :
    (F).mapIdem EquationalSignedTheory.evenDomain ≤ Idem.pull (θ) (t) ∧
    (F).mapIdem EquationalSignedTheory.oddDomain ≤ Idem.pull (θ) (Idem.pull (negationMap M) (t)) := by
  have bounds := elementary_bounds G d (ArithmeticWordSelector.functional_PA G OriginalTrace.agreement_PA) A hA M
  obtain ⟨even, odd⟩ :
      (∀ x : M, (alpha G d).val.Evalb ![x] → (NamedArithmeticProofSearch.positive A (φ)).val.Evalb ![x]) ∧
      (∀ x : M, (beta G d).val.Evalb ![x] → (NamedArithmeticProofSearch.negative A (φ)).val.Evalb ![x]) := by
    simpa [models_iff, signedBounds] using bounds
  rw [EquationalSignedTheory.model_even G OriginalTrace.agreement_PA d hd M,
    EquationalSignedTheory.model_odd G OriginalTrace.agreement_PA d hd M,
    theta_theory_pull, theta_refutation_pull]
  exact ⟨ArithmeticSetModelLaws.setIdem_le even, ArithmeticSetModelLaws.setIdem_le odd⟩

include hd hA in
theorem comparison (disjoint : ∀ s : Obj 𝗣𝗔 M ArithmeticLiteralModel.sentencePredicate,
    ¬ ((ArithmeticLiteralModel.theoremPredicate A).val.Evalb ![s.val] ∧
      (ArithmeticLiteralModel.theoremPredicate A).val.Evalb ![NamedArithmeticProofSearch.negationWord M s.val])) :
    ∃ g : omegaObject 𝗣𝗔 ⟶ omegaObject 𝗣𝗔, isTotal g ∧
      Idem.pull ((SyntacticModel.modelFunctor 𝗣𝗔 M).map g ≫ (θ)) (t) = ⊥ ∧
      Idem.pull ((SyntacticModel.modelFunctor 𝗣𝗔 M).map g ≫ (θ)) (Idem.pull (negationMap M) (t)) = ⊥ ∧
      (t) ⊔ Idem.pull (negationMap M) (t) ≠ ⊤ := by
  obtain ⟨even, odd⟩ := diagonal_bounds d hd A hA M
  exact ArithmeticComparisonTarget.comparison_at_diagonal A M SectionMorphism.evaluator
    SectionMorphism.evaluator_isTuring (φ) (free) disjoint even odd

include hd hA in
theorem interpreted_domains (disjoint : ∀ s : Obj 𝗣𝗔 M ArithmeticLiteralModel.sentencePredicate,
    ¬ ((ArithmeticLiteralModel.theoremPredicate A).val.Evalb ![s.val] ∧
      (ArithmeticLiteralModel.theoremPredicate A).val.Evalb ![NamedArithmeticProofSearch.negationWord M s.val])) :
    let H := support (t)
    let R := support (Idem.pull (negationMap M) (t))
    H ∩ R = ∅ ∧ H ∪ R ⊂ Set.univ := by
  dsimp only
  obtain ⟨_, _, _, _, proper⟩ := comparison d hd A hA M disjoint
  constructor
  · rw [← support_inf, theory_consistent M A disjoint, support_bot]
  · apply lt_of_le_of_ne (Set.subset_univ _)
    intro cover
    apply proper
    apply support_injective
    rwa [support_sup, support_top]

end Models

variable (consistent : Entailment.Consistent (ArithmeticNamedProofConnectives.system A))

include hd hA consistent in
theorem source_noncoverage :
    ArithmeticDomainExtension.sentenceTheory A ⊔
      Idem.pull ArithmeticDomainExtension.sentenceNegation (ArithmeticDomainExtension.sentenceTheory A) ≠ ⊤ := by
  obtain ⟨_, _, _, _, proper⟩ := comparison d hd A hA ℕ
    (fun s => NamedGammaEvidenceSoundness.standard_sentence_evidence_disjoint A hA consistent s.val s.property)
  exact ArithmeticDomainExtension.source_noncoverage ℕ A proper

include hd hA consistent in
theorem total_undecidable_family :
    ∃ g : Ω ⟶ Ω, isTotal g ∧ ∃ k : ℕ → ℕ,
      (∀ n : ℕ, k n ∈ (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map g.hom n) ∧
      ∀ n : ℕ,
        let ψ := instanceFormula G d (k n)
        (φ).substitute 0 (numeral (k n)) = some ψ ∧ ψ.freeVariables = [] ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A ψ ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A (.neg ψ) := by
  obtain ⟨g, hg, positive, negative, _⟩ := comparison d hd A hA ℕ
    (fun s => NamedGammaEvidenceSoundness.standard_sentence_evidence_disjoint A hA consistent s.val s.property)
  let arrow : Ω ⟶ Ω := InducedCategory.homMk g
  exact ⟨arrow, InducedCategory.hom_ext hg,
    ArithmeticInternalComparison.undecidable_values A (alpha G d).val g hg positive negative⟩

include hd hA consistent in
theorem ultrapower_noncoverage {I : Type} (U : Ultrafilter I) :
    theory (ArithmeticUltrapower.Model U) A ⊔ Idem.pull (negationMap (ArithmeticUltrapower.Model U))
      (theory (ArithmeticUltrapower.Model U) A) ≠ ⊤ := by
  obtain ⟨_, _, _, _, proper⟩ := comparison d hd A hA (ArithmeticUltrapower.Model U)
    (fun s => NamedGammaEvidenceSoundness.ultrapower_sentence_evidence_disjoint A hA consistent U s.val s.property)
  exact proper

end CategoricalEssentialIncompleteness.V46.EquationalArithmeticComparison
