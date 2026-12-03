/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalRecursion
public import CategoricalEssentialIncompleteness.V46KleeneSectionMorphisms
public import CategoricalEssentialIncompleteness.V46ArithmeticUniformSentence

/-! # The sentence morphism from the actual fixed-section program

Theorem 8.6 composes the inclusion of the total program for specialization
with substitution into its chosen diagonal formula. Its two diagonal domains
use the even and odd outputs of the same universal program.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.PCategoryStruct
open FailureOfComposition FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.SectionMorphism
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
local notation "N" => omegaObject 𝗣𝗔
local notation "G" => computationGraph

def parityDiagonal := (diag N ≫ evaluator) ≫ (omegaCoprodIso 𝗣𝗔).inv

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "F" => SyntacticModel.modelFunctor 𝗣𝗔 M

theorem diagonal_graph (x y : M) :
    y ∈ (F).map (diag N ≫ evaluator) x ↔ (G).val.Evalb ![x,x,y] := by
  rw [(F).map_comp,mem_comp]
  have h (z w : M) : y ∈ (F).map evaluator (z,w) ↔ (G).val.Evalb ![z,w,y] :=
    (ArithmeticDiagonalCodes.mem_model_relation M evaluator (z,w) y).trans (evaluator_relation z w y)
  constructor
  · rintro ⟨p,hp,hy⟩
    obtain rfl := (ArithmeticDiagonalCodes.mem_source_diagonal M x p).mp hp
    exact (h x x).mp hy
  · intro hy
    exact ⟨(x,x),(ArithmeticDiagonalCodes.mem_source_diagonal M x _).mpr rfl,
      (h x x).mpr hy⟩

theorem diagonal_value (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ ChosenTrace.agreement B)
    (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence B d) (x y : M) :
    y ∈ (F).map (diag N ≫ evaluator) x ↔ B.val.Evalb ![(d:M),x,y] :=
  (diagonal_graph x y).trans
    ((ChosenTrace.agreement_at B hb x x y).symm.trans (diagonal_eval B d hd x y).symm)

theorem even_domain (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ ChosenTrace.agreement B)
    (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence B d) (x : M) :
    (∃ m : M, Sum.inl m ∈ (F).map parityDiagonal x) ↔ (alpha B d).val.Evalb ![x] := by
  rw [alpha_eval]
  apply exists_congr
  intro m
  rw [parityDiagonal,(F).map_comp,mem_comp]
  change (∃ y : M, y ∈ (F).map (diag N ≫ evaluator) x ∧ Sum.inl m ∈ (F).map (omegaCoprodIso 𝗣𝗔).inv y) ↔ _
  simp only [diagonal_value B hb d hd,PartialSearchLift.mem_parity_decode_inl]
  exact ⟨fun ⟨_,hy,he⟩ => he ▸ hy,fun hy => ⟨_,hy,rfl⟩⟩

theorem odd_domain (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ ChosenTrace.agreement B)
    (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence B d) (x : M) :
    (∃ m : M, Sum.inr m ∈ (F).map parityDiagonal x) ↔ (beta B d).val.Evalb ![x] := by
  rw [beta_eval]
  apply exists_congr
  intro m
  rw [parityDiagonal,(F).map_comp,mem_comp]
  change (∃ y : M, y ∈ (F).map (diag N ≫ evaluator) x ∧ Sum.inr m ∈ (F).map (omegaCoprodIso 𝗣𝗔).inv y) ↔ _
  simp only [diagonal_value B hb d hd,PartialSearchLift.mem_parity_decode_inr]
  exact ⟨fun ⟨_,hy,he⟩ => he ▸ hy,fun hy => ⟨_,hy,rfl⟩⟩

end Models

/-- An index represents the composite of the diagonal and the Turing morphism
precisely when PA proves the diagonal equation for that index. -/
theorem represents_diagonal (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ ChosenTrace.agreement B) (d : ℕ) :
    numerical d = diag N ≫ evaluator ↔ 𝗣𝗔 ⊢ diagonalSentence B d := by
  constructor
  · intro represents
    apply complete.{0} 𝗣𝗔
    intro M _ _
    let F := SyntacticModel.modelFunctor 𝗣𝗔 M
    have equation (x y : M) : B.val.Evalb ![(d:M),x,y] ↔ B.val.Evalb ![x,x,y] := by
      calc
        _ ↔ (G).val.Evalb ![(d:M),x,y] := ChosenTrace.agreement_at B hb _ x y
        _ ↔ y ∈ F.map (numerical d) x :=
          ((ArithmeticDiagonalCodes.mem_model_relation M (numerical d) x y).trans (numerical_relation d x y)).symm
        _ ↔ y ∈ F.map (diag N ≫ evaluator) x := by rw [represents]
        _ ↔ _ := (diagonal_graph x y).trans (ChosenTrace.agreement_at B hb x x y).symm
    simpa [models_iff,diagonalSentence,numeral_eq_natCast_app] using equation
  · intro hd
    apply CodedHom.ext
    apply SyntacticPredicates.programClass_ext 𝗣𝗔
    intro M _ _ x y
    calc
      _ ↔ (G).val.Evalb ![(d:M),x,y] := numerical_relation d x y
      _ ↔ B.val.Evalb ![(d:M),x,y] := (ChosenTrace.agreement_at B hb _ x y).symm
      _ ↔ y ∈ (SyntacticModel.modelFunctor 𝗣𝗔 M).map (diag N ≫ evaluator) x :=
        (diagonal_value B hb d hd x y).symm
      _ ↔ _ := ArithmeticDiagonalCodes.mem_model_relation M (diag N ≫ evaluator) x y

local notation "E₀" => ArithmeticIndexedAxioms.parameter
local notation "S₀" => ArithmeticIndexedAxioms.sentence

local notation "J" => PrintedSentenceMorphism.comparison.functor

theorem parameter_mem (a e : ℕ) :
    EquationalParameters.specialize a e ∈ (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map (parameter a) e := by
  apply (ArithmeticDiagonalCodes.mem_model_relation ℕ (parameter a) e _).mpr
  change SyntacticModel.programRelation 𝗣𝗔 ℕ (parameter a).val e (EquationalParameters.specialize a e)
  exact (parameter_relation a e _).mpr (by rw [natCast_nat])

/-- The total sentence morphism with its factorization and the word at each parameter. -/
structure SentenceAction (i : E₀ ⟶ E₀) (t : E₀ ⟶ S₀) (code : ℕ → ℕ) where
  hom : PrintedSentenceMorphism.parameter ⟶ PrintedSentenceMorphism.sentence
  composite : hom = (J).map i ≫ (J).map t
  value : ∀ e, PrintedSentenceMorphism.word (PrintedSentenceMorphism.interpretation.map hom
    (PrintedSentenceMorphism.point e)) = code e

/-- Transport the composite, its two factors and its action through the same comparison. -/
def SentenceAction.ofSource {i : E₀ ⟶ E₀} {t : E₀ ⟶ S₀} {code : ℕ → ℕ}
    (q : ArithmeticUniformSearch.SourceComposite (D := SyntacticPredicates.TotalSplit 𝗣𝗔) i t)
    (hq : ∀ e : ℕ, (PrintedSentenceMorphism.original.map q.hom
      (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val = code e) : SentenceAction i t code where
  hom := (J).map q.hom
  composite := (congrArg (J).map q.hom_eq).trans ((J).map_comp i t)
  value e := (PrintedSentenceMorphism.word_at q.hom e).trans (hq e)

theorem source_word (g : N ⟶ N) (hg : RestrictionCategory.isTotal g)
    (φ : NamedArithmeticSignature.Formula) (hφ : ∀ y, y ∈ φ.freeVariables → y = 0)
    (e n : ℕ) (hn : n ∈ (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map g e) :
    (PrintedSentenceMorphism.original.map (ArithmeticUniformSearch.sentenceData g hg φ hφ).hom
      (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val = NamedArithmeticFixedSubstitution.value φ n :=
  ArithmeticUniformSearch.sentenceFromTotal_value ℕ g hg φ hφ e n hn

opaque sentenceAction (B : 𝚺₁.Semisentence 3) (d a : ℕ) :
    SentenceAction (ArithmeticUniformSearch.totalEndomorphism (parameter a) (parameter_total a))
      (NamedArithmeticLiteralTotal.theta (namedAlpha B d) (free_variables B d))
      (fun e => theta B d (EquationalParameters.specialize a e)) :=
  SentenceAction.ofSource
    (ArithmeticUniformSearch.sentenceData (parameter a) (parameter_total a) (namedAlpha B d) (free_variables B d))
    (fun e => source_word (parameter a) (parameter_total a) (namedAlpha B d) (free_variables B d)
      e (EquationalParameters.specialize a e) (parameter_mem a e))

abbrev sentenceMorphism (B : 𝚺₁.Semisentence 3) (d a : ℕ) :
    PrintedSentenceMorphism.parameter ⟶ PrintedSentenceMorphism.sentence := (sentenceAction B d a).hom

theorem sentence_composite (B : 𝚺₁.Semisentence 3) (d a : ℕ) : sentenceMorphism B d a =
    (J).map (X := E₀) (Y := E₀) (ArithmeticUniformSearch.totalEndomorphism (parameter a) (parameter_total a)) ≫
      (J).map (X := E₀) (Y := S₀) (NamedArithmeticLiteralTotal.theta (namedAlpha B d) (free_variables B d)) :=
  (sentenceAction B d a).composite

theorem sentence_value (B : 𝚺₁.Semisentence 3) (d a e : ℕ) :
    PrintedSentenceMorphism.word (PrintedSentenceMorphism.interpretation.map (sentenceMorphism B d a)
      (PrintedSentenceMorphism.point e)) = theta B d (EquationalParameters.specialize a e) :=
  (sentenceAction B d a).value e

private theorem independent_word (B : 𝚺₁.Semisentence 3) (d : ℕ) (n : ℕ → ℕ)
    (H : KleeneIndexedTheories.NativeSignedSearch.IndependentSentenceAssignment B d n) (e : ℕ)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms B e))) :
    KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms B e) (theta B d (n e)) := by
  obtain ⟨q,hq,hi⟩ := H
  exact (congrArg (KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms B e)) (hq e)).mp (hi e hc)

/-- Keep the index chosen for the diagonal in Section 8.2 when forming
the search and its sentence code in Section 8.3. -/
theorem signed_sentence_at_diagonal (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ ChosenTrace.agreement B)
    (d : ℕ) (represents : numerical d = diag N ≫ evaluator) :
    let a := ChosenTrace.signedSearchIndex B d
    searchLaws B d (ChosenTrace.provability B) a ∧
      (∀ e : ℕ, PrintedSentenceMorphism.word (PrintedSentenceMorphism.interpretation.map
        (sentenceMorphism B d a) (PrintedSentenceMorphism.point e))=theta B d (EquationalParameters.specialize a e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms B e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms B e)
          (theta B d (EquationalParameters.specialize a e)) := by
  have h := ChosenTrace.assignment_at_diagonal B hb d ((represents_diagonal B hb d).mp represents)
  exact ⟨h.1,sentence_value B d (ChosenTrace.signedSearchIndex B d),independent_word B d _ h.2⟩

/-- One signed search supplies the total fixed-section morphism before the
fiber is chosen. Its composite gives the two exclusions in every consistent
standard fiber. -/
theorem signed_sentences (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ ChosenTrace.agreement B) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence B d) ∧ searchLaws B d (ChosenTrace.provability B) a ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms B e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms B e)
          (PrintedSentenceMorphism.word (PrintedSentenceMorphism.interpretation.map (sentenceMorphism B d a)
            (PrintedSentenceMorphism.point e))) := by
  obtain ⟨d,a,hd,ha,H⟩ := ChosenTrace.independent_assignment B hb
  refine ⟨d,a,hd,ha,?_⟩
  intro e hc
  exact (congrArg (KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms B e))
    (sentence_value B d a e)).mpr (independent_word B d _ H e hc)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.SectionMorphism
