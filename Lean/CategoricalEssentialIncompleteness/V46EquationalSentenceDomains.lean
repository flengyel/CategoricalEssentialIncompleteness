/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalArithmeticComparison
public import CategoricalEssentialIncompleteness.V46KleeneOriginalProofPullback
public import CategoricalEssentialIncompleteness.V46ArithmeticWordSearch

/-! # The conclusion program and its range on arithmetic sentence words

For a fixed axiom predicate, the sentence proof object is the pullback of the
formula conclusion along the inclusion of closed formulas. Its conclusion
program writes the word of the proved sentence. The image and the negation
morphism can therefore be interpreted on the same sentence codes in every
model of PA. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.Limits
open FailureOfComposition FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRanges
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.EquationalSentenceDomains
open SyntacticPredicates SyntacticLists NamedArithmeticSignature
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
open ArithmeticSetModelLaws
local notation "S" => ArithmeticWordSentences.predicate
local notation "σ" => ArithmeticWordSentences.sentenceIso
local notation "J" => realization 𝗣𝗔
local notation "G" => OriginalTrace.graph
local notation "A" => EquationalArithmeticComparison.formulaAxioms

def formulaIso : CategoryTheory.Iso (C := PredicateCategory 𝗣𝗔)
    ArithmeticLiteralModel.sentenceSyntax.algebra.a.2
    (SyntaxLabelRecords.printedCarrier bound variableSymbols functionSymbols relationSymbols true) :=
  (SyntacticSyntax.Postfix.plainCarrierIso 𝗣𝗔 true termPolynomial formulaPolynomial).symm ≪≫
    SyntaxLabelRecords.wordIso bound variableSymbols functionSymbols relationSymbols true 𝗣𝗔

def sentenceChart := ArithmeticLiteralModel.sentenceChart.symm ≪≫ (σ)
def sentenceInclusion := sentenceChart.inv ≫ ArithmeticLiteralModel.sentenceSyntax.sentenceInclusion ≫ formulaIso.hom

def conclusion (Γ : Carrier) : @Quiver.Hom (PredicateCategory 𝗣𝗔) _
    (ArithmeticLiteralModel.proofObject ((A) Γ)) (S) :=
  ArithmeticLiteralModel.conclusion ((A) Γ) ≫ (σ).hom

theorem sentence_pullback (Γ : Carrier) :
    let c := ArithmeticLiteralModel.formulaConclusion ((A) Γ)
    let j := ArithmeticLiteralModel.sentenceSyntax.sentenceInclusion
    IsPullback (pullback.fst c j) (conclusion Γ) (c ≫ formulaIso.hom) sentenceInclusion := by
  dsimp only
  apply (IsPullback.of_hasPullback (ArithmeticLiteralModel.formulaConclusion ((A) Γ))
    ArithmeticLiteralModel.sentenceSyntax.sentenceInclusion).of_iso
      (Iso.refl _) (Iso.refl _) sentenceChart formulaIso
  · simp
  · simp [conclusion, ArithmeticLiteralModel.conclusion, SyntacticGeneratedTheory.sentenceConclusion,
      sentenceChart, Category.assoc]
  · simp
  · simp [sentenceInclusion]

def negation : @Quiver.Hom (PredicateCategory 𝗣𝗔) _ (S) (S) :=
  (σ).inv ≫ ArithmeticLiteralModel.negation ≫ (σ).hom

abbrev substitutionOn (B : 𝚺₁.Semisentence 3) (d : ℕ) :
    ArithmeticIndexedAxioms.parameter ⟶ ArithmeticWordSentences.object :=
  (EquationalArithmeticComparison.diagonalSubstitution B d).source

abbrev substitution (d : ℕ) := substitutionOn G d

theorem substitution_normalized (d : ℕ) :
    PrintedSentenceMorphism.comparison.functor.map (X := ArithmeticIndexedAxioms.parameter)
      (Y := ArithmeticWordSentences.object) (substitution d) =
      EquationalArithmeticComparison.numeralSubstitution d :=
  (EquationalArithmeticComparison.diagonalSubstitution G d).normalized

def theory (Γ : Carrier) : Idem ArithmeticWordSentences.object.obj :=
  Ranges.range ((J).map (conclusion Γ)).hom

def sentenceNegation : ArithmeticWordSentences.object.obj ⟶ ArithmeticWordSentences.object.obj :=
  ((J).map negation).hom

def conclusionIndex (Γ : Carrier) : ℕ := OriginalTrace.ProofCodes.index 𝗣𝗔 (conclusion Γ)
def provability (Γ : Carrier) : Carrier := imageCarrier (OriginalTrace.sectionGraph (conclusionIndex Γ))

theorem index_represents (Γ : Carrier) :
    ProofSearch.Uniform 𝗣𝗔 (OriginalTrace.sectionGraph (conclusionIndex Γ)) (chosenGraph 𝗣𝗔 (conclusion Γ)).graph :=
  OriginalTrace.ProofCodes.index_represents 𝗣𝗔 _

section Models
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "F" => SyntacticLists.F 𝗣𝗔 M
local notation "H" => PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 M

theorem provability_graph (Γ : Carrier) (z : M) :
    (provability Γ).val.Evalb ![z] ↔ ∃ p : M, relation 𝗣𝗔 (conclusion Γ) M p z := by
  rw [provability, imageCarrier_eval]
  exact exists_congr fun p => (SyntacticModel.uniform_model 𝗣𝗔 M (index_represents Γ) p z).trans
    (chosenGraph_eval 𝗣𝗔 (conclusion Γ) M p z)

theorem provability_points (Γ : Carrier) (z : M) :
    (provability Γ).val.Evalb ![z] ↔
      ∃ p : Obj 𝗣𝗔 M (ArithmeticLiteralModel.proofObject ((A) Γ)), ((F).map (conclusion Γ) p).val = z := by
  rw [provability_graph, ← SyntacticGeneratedAxioms.imageCarrier_points, imageCarrier_eval]
  exact exists_congr fun p => (chosenGraph_eval 𝗣𝗔 (conclusion Γ) M p z).symm

theorem provability_written (Γ : Carrier) (s : Obj 𝗣𝗔 M ArithmeticLiteralModel.sentencePredicate) :
    (provability Γ).val.Evalb ![SyntaxLabelRecords.fromPolynomialWord bound s.val] ↔
      (ArithmeticLiteralModel.theoremPredicate ((A) Γ)).val.Evalb ![s.val] := by
  rw [provability_points, ArithmeticLiteralModel.theorem_iff_image]
  refine exists_congr fun p => ?_
  rw [conclusion, Functor.map_comp_apply, ← ArithmeticWordSentences.write_value M s]
  let encode := ((F).mapIso (σ)).toEquiv
  change (encode ((F).map (ArithmeticLiteralModel.conclusion ((A) Γ)) p)).val = (encode s).val ↔ _
  exact Subtype.val_injective.eq_iff.trans encode.injective.eq_iff

theorem provability_sentence (Γ : Carrier) (z : M) :
    (provability Γ).val.Evalb ![z] → (S).val.Evalb ![z] := by
  rintro hz
  obtain ⟨p, rfl⟩ := (provability_points M Γ z).mp hz
  exact ((F).map (conclusion Γ) p).property

abbrev encode (s : (H).obj ((J).obj ArithmeticLiteralModel.sentencePredicate)) :
    (H).obj ArithmeticWordSentences.object := (H).map ((J).map (σ).hom) s

theorem encode_value (s : (H).obj ((J).obj ArithmeticLiteralModel.sentencePredicate)) :
    (encode M s).val.val = SyntaxLabelRecords.fromPolynomialWord bound s.val.val := by
  have h := congrArg Subtype.val (ArithmeticLiteralCoordinates.chart_map M (σ).hom s)
  exact h.trans (ArithmeticWordSentences.write_value M (ArithmeticLiteralCoordinates.chart M _ s))

def modelTheory (Γ : Carrier) : Idem (PartialFun.of ((H).obj ArithmeticWordSentences.object)) :=
  Ranges.range (someMap ((H).map ((J).map (conclusion Γ))))

def modelNegation : PartialFun.of ((H).obj ArithmeticWordSentences.object) ⟶
    PartialFun.of ((H).obj ArithmeticWordSentences.object) :=
  someMap ((H).map ((J).map negation))

def modelSubstitution (d : ℕ) : PartialFun.of M ⟶ PartialFun.of ((H).obj ArithmeticWordSentences.object) :=
  someMap (fun n => (H).map (substitution d) (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 M n))

theorem model_support (Γ : Carrier) (s : (H).obj ArithmeticWordSentences.object) :
    s ∈ support (modelTheory M Γ) ↔ (provability Γ).val.Evalb ![s.val.val] := by
  rw [modelTheory, range_some_support, provability_points]
  let d := ArithmeticLiteralCoordinates.chart M (ArithmeticLiteralModel.proofObject ((A) Γ))
  let e := ArithmeticLiteralCoordinates.chart M (S)
  have square (p) := ArithmeticLiteralCoordinates.chart_map M (conclusion Γ) p
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨d p, congrArg Subtype.val ((square p).symm.trans (congrArg e hp))⟩
  · rintro ⟨p, hp⟩
    refine ⟨d.symm p, e.injective ?_⟩
    rw [square]
    change (F).map (conclusion Γ) (d (d.symm p)) = e s
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hp

theorem negation_square (s : (H).obj ((J).obj ArithmeticLiteralModel.sentencePredicate)) :
    (H).map ((J).map negation) (encode M s) = encode M ((H).map ((J).map ArithmeticLiteralModel.negation) s) := by
  change ((J) ⋙ (H)).map negation (((J) ⋙ (H)).map (σ).hom s) =
    ((J) ⋙ (H)).map (σ).hom (((J) ⋙ (H)).map ArithmeticLiteralModel.negation s)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  simp [negation]

theorem negation_value (s : (H).obj ArithmeticWordSentences.object) :
    ((H).map ((J).map negation) s).val.val = ArithmeticWordSearch.negation s.val.val := by
  let e := (((J) ⋙ (H)).mapIso (σ)).toEquiv
  obtain ⟨w, rfl⟩ := e.surjective s
  change ((H).map ((J).map negation) (encode M w)).val.val = _
  rw [negation_square, encode_value, ArithmeticLiteralCoordinates.negation_value,
    ArithmeticWordSearch.converted_negation]
  exact congrArg (ArithmeticWordSearch.negation (M := M)) (encode_value M w).symm

private theorem writtenMap_value (q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence)
    (x : (H).obj ArithmeticIndexedAxioms.parameter) :
    ((H).map (q ≫ ArithmeticWordSentences.encode) x).val.val =
      SyntaxLabelRecords.fromPolynomialWord bound ((H).map q x).val.val := by
  rw [Functor.map_comp_apply]
  exact encode_value M ((H).map q x)

private theorem writtenFormula_value (φ : Formula) (hφ : ∀ y, y ∈ φ.freeVariables → y = 0)
    {v : ℕ → ℕ}
    (a : EquationalArithmeticComparison.WrittenSubstitution (NamedArithmeticLiteralTotal.theta φ hφ) v)
    (x : M) :
    ((H).map a.source (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 M x)).val.val =
      SyntaxLabelRecords.fromPolynomialWord bound (NamedArithmeticFixedSubstitution.value φ x) := by
  rw [a.source_eq]
  exact (writtenMap_value M (NamedArithmeticLiteralTotal.theta φ hφ) _).trans
    (congrArg (SyntaxLabelRecords.fromPolynomialWord bound)
      (NamedArithmeticLiteralTotal.canonical_value_at φ hφ M x))

private theorem substitutionOn_value (B : 𝚺₁.Semisentence 3) (d : ℕ) (x : M) :
    ((H).map (substitutionOn B d) (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 M x)).val.val =
      ArithmeticWordSearch.thetaValue B d x :=
  writtenFormula_value M (namedAlpha B d) (free_variables B d)
    (v := ArithmeticWordSentences.thetaWord B d) (EquationalArithmeticComparison.diagonalSubstitution B d) x

theorem substitution_value (d : ℕ) (x : M) :
    ((H).map (substitution d) (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 M x)).val.val =
      ArithmeticWordSearch.thetaValue G d x :=
  substitutionOn_value M G d x

theorem interpreted_theory (Γ : Carrier) :
    (ArithmeticDomainExtension.canonicalExtension M).mapIdem (theory Γ) = modelTheory M Γ := by
  apply Idem.ext
  exact ((ArithmeticDomainExtension.canonicalExtension M).map_range ((J).map (conclusion Γ)).hom).trans
    (congrArg (fun f => (Ranges.range f).hom) (ArithmeticDomainExtension.canonical_map_total M ((J).map (conclusion Γ))))

theorem interpreted_negation : (ArithmeticDomainExtension.canonicalExtension M).toFunctor.map sentenceNegation = modelNegation M :=
  ArithmeticDomainExtension.canonical_map_total M ((J).map negation)

end Models

theorem provability_implies_sentence_PA (Γ : Carrier) : 𝗣𝗔 ⊢ inclusionSentence (provability Γ) (S) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, inclusionSentence_eval]
  exact provability_sentence M Γ

theorem range_class (Γ : Carrier) : (theory Γ).hom.hom.val = predicateClass 𝗣𝗔 (provability Γ) := by
  apply programClass_ext 𝗣𝗔
  intro M _ _ x y
  change SyntacticModel.programRelation 𝗣𝗔 M (rangeClass 𝗣𝗔 ((J).map (conclusion Γ)).hom.hom.val) x y ↔ _
  rw [SyntacticSentenceImages.rangeClass_model, predicateClass_model, provability_graph]
  change (x = y ∧ ∃ p : M, relation 𝗣𝗔 (conclusion Γ) M p x) ↔
    (∃ p : M, relation 𝗣𝗔 (conclusion Γ) M p x) ∧ y = x
  exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

end CategoricalEssentialIncompleteness.V46.EquationalSentenceDomains
