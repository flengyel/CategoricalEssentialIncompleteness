/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordCodes
public import CategoricalEssentialIncompleteness.V46KleeneOriginalProgramPairing

/-! # The object of arithmetic sentences in the constructor-record coding

The restriction of the word isomorphism to closed formulas identifies the
value of the numeral-substitution morphism in the coding of Sections 6–8. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory
open FailureOfComposition FailureOfComposition.TypedProgramCategory

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordSentences
open NamedArithmeticSignature SyntacticPredicates SyntaxLabelRecords
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
open PrintedSentenceMorphism
local notation "N" => ArithmeticIndexedAxioms.sentencePredicate

def predicate : Carrier :=
  let W := fromWordGraph bound
  .mkSigma “z. ∃ w, !(N).val w ∧ !W.val z w”

def writing : ProofSearch.Graph :=
  let W := fromWordGraph bound
  .mkSigma “w z. !(N).val w ∧ !W.val z w”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp] theorem predicate_eval (z : M) : predicate.val.Evalb ![z] ↔
    ∃ w : M, (N).val.Evalb ![w] ∧ z = fromPolynomialWord bound w := by simp [predicate]

@[simp] theorem writing_eval (w z : M) : writing.val.Evalb ![w,z] ↔
    (N).val.Evalb ![w] ∧ z = fromPolynomialWord bound w := by simp [writing]

theorem read_written (w : M) (hw : (N).val.Evalb ![w]) :
    toPolynomialWord bound (fromPolynomialWord bound w) = w := by
  have h := ((ConcreteNamedComparison.literalSentenceCarrier_eval 𝗣𝗔
    variableSymbols functionSymbols relationSymbols bound M w).mp hw).1
  have h' := (SyntacticSyntax.Postfix.carrier_plain_model true termPolynomial formulaPolynomial w).mpr h
  exact to_from variableSymbols functionSymbols relationSymbols bound w
    ((SyntacticSyntax.Postfix.carrier_eval true termPolynomial formulaPolynomial w).mp h').1

end Models

theorem predicate_standard (z : ℕ) : predicate.val.Evalb ![z] ↔ z ∈ ArithmeticWordCodes.SentenceCodes := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := (predicate_eval z).mp h
    have hplain := ((ConcreteNamedComparison.literalSentenceCarrier_eval 𝗣𝗔
      variableSymbols functionSymbols relationSymbols bound ℕ w).mp hw).1
    have hf := (SyntacticSyntax.Postfix.carrier_plain_model true termPolynomial formulaPolynomial w).mpr hplain
    obtain ⟨φ,rfl⟩ := (NamedPostfixEncoding.standard_codes_surjective functionSymbols relationSymbols bound).2 w hf
    exact (ArithmeticWordCodes.word_mem_sentenceCodes φ).mpr ((ArithmeticIndexedPAEnumeration.sentence_formulaCode φ).mp hw)
  · intro hz
    obtain ⟨φ, closed, rfl⟩ := (ArithmeticWordCodes.mem_sentenceCodes_iff z).mp hz
    exact (predicate_eval _).mpr
      ⟨formulaCode φ, (ArithmeticIndexedPAEnumeration.sentence_formulaCode φ).mpr closed, rfl⟩

def write : GraphMorphism 𝗣𝗔 N predicate where
  graph := writing
  support := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff, SyntacticPredicates.supportSentence_eval]
    intro w z h
    have hw := (writing_eval w z).mp h
    exact ⟨hw.1,(predicate_eval z).mpr ⟨w,hw⟩⟩
  total := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff, SyntacticPredicates.totalSentence_eval]
    exact fun w hw => ⟨_,(writing_eval w _).mpr ⟨hw,rfl⟩,fun z hz => ((writing_eval w z).mp hz).2⟩

theorem write_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (w : SyntacticLists.Obj 𝗣𝗔 M N) :
    ((SyntacticLists.F 𝗣𝗔 M).map (representedArrow 𝗣𝗔 write) w).val = fromPolynomialWord bound w.val :=
  ((writing_eval _ _).mp ((PredicateInterpretation.map_class_eq_iff 𝗣𝗔 M write w _).mp rfl)).2

abbrev object := (realization 𝗣𝗔).obj predicate
abbrev sentence := comparison.functor.obj object
abbrev encode : ArithmeticIndexedAxioms.sentence ⟶ object :=
  (realization 𝗣𝗔).map (representedArrow 𝗣𝗔 write)

def code (x : interpretation.obj sentence) : ℕ := ((domainIso object).inv x).val.val

theorem encode_value (w : original.obj ArithmeticIndexedAxioms.sentence) :
    (original.map encode w).val.val = fromPolynomialWord bound w.val.val := by
  have h := (PredicateInterpretation.canonicalDomainFunctor_graph 𝗣𝗔 ℕ encode w _).mp rfl
  exact ((writing_eval _ _).mp ((write.programClass_model ℕ _ _).mp h)).2

theorem encode_code (x : interpretation.obj PrintedSentenceMorphism.sentence) :
    code (interpretation.map (comparison.functor.map encode) x) =
      fromPolynomialWord bound (PrintedSentenceMorphism.word x) := by
  let w := (domainIso ArithmeticIndexedAxioms.sentence).inv x
  have hx : (domainIso _).hom w = x := by simp [w]
  conv_lhs => rw [← hx,domain_natural]
  simpa [code,w,PrintedSentenceMorphism.word] using encode_value w

local notation "E₀" => ArithmeticIndexedAxioms.parameter
local notation "S₀" => ArithmeticIndexedAxioms.sentence
local notation "J" => comparison.functor
abbrev writeSentence : PrintedSentenceMorphism.sentence ⟶ sentence := comparison.functor.map (X := S₀) (Y := object) encode

section
variable {i : E₀ ⟶ E₀} {t : E₀ ⟶ S₀} {v : ℕ → ℕ} (q : SectionMorphism.SentenceAction i t v)

def writeAction : parameter ⟶ sentence := q.hom ≫ writeSentence

theorem writeAction_composite : writeAction q = (J).map i ≫ (J).map t ≫ writeSentence := by
  rw [writeAction, q.composite, Category.assoc]

end

def selector (B : 𝚺₁.Semisentence 3) (d a : ℕ) : parameter ⟶ sentence :=
  writeAction (SectionMorphism.sentenceAction B d a)

theorem selector_composite (B : 𝚺₁.Semisentence 3) (d a : ℕ) : selector B d a =
    (J).map (X := E₀) (Y := E₀)
      (ArithmeticUniformSearch.totalEndomorphism (SectionMorphism.parameter a) (SectionMorphism.parameter_total a)) ≫
    (J).map (X := E₀) (Y := S₀) (NamedArithmeticLiteralTotal.theta (namedAlpha B d) (free_variables B d)) ≫ writeSentence :=
  writeAction_composite (SectionMorphism.sentenceAction B d a)

def thetaWord (B : 𝚺₁.Semisentence 3) (d n : ℕ) : ℕ :=
  ArithmeticWordCodes.word (instanceFormula B d n)

theorem selector_value (B : 𝚺₁.Semisentence 3) (d a e : ℕ) :
    code (interpretation.map (selector B d a) (point e)) = thetaWord B d (EquationalParameters.specialize a e) := by
  change code (interpretation.map (SectionMorphism.sentenceMorphism B d a ≫ writeSentence) (point e)) = _
  rw [Functor.map_comp_apply, encode_code, SectionMorphism.sentence_value,
    (instance_word B d (EquationalParameters.specialize a e)).1]
  rfl

def sentenceIso : Iso (C := PredicateCategory 𝗣𝗔) N predicate := by
  apply PredicateInterpretation.isoOfModelsBijective 𝗣𝗔 write
  intro M _ _
  constructor
  · intro w v he
    apply Subtype.ext
    have h := congrArg (toPolynomialWord bound)
      ((write_value M w).symm.trans ((congrArg Subtype.val he).trans (write_value M v)))
    simpa only [read_written w.val w.property,read_written v.val v.property] using h
  · intro z
    obtain ⟨w,hw,hz⟩ := (predicate_eval z.val).mp z.property
    exact ⟨⟨w,hw⟩,Subtype.ext ((write_value M _).trans hz.symm)⟩

end CategoricalEssentialIncompleteness.V46.ArithmeticWordSentences
