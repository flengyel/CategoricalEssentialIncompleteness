/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrintedProgramCategory
public import CategoricalEssentialIncompleteness.V46ArithmeticDiagonalCodesTuring

/-! # The equational Turing morphism and its fixed sections

In the product coordinates of Section 6 the morphism represented by the
universal index applies its first argument to the second. The total morphism
represented by the fixed-section index of Lemma 6.1 supplies the parameter
in the two categorical equations used in Section 8.3.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.PCategoryStruct CategoryTheory.CoprodStruct
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.TypedProgramCategory
open FailureOfComposition.TypedRecursionCategory FailureOfComposition.TypedNearProduct
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.SectionMorphism
open EquationalParameters
local notation "N" => omegaObject 𝗣𝗔
local notation "G" => computationGraph
local notation "Ω" => (CodedObjectMembership.STObjectCode.omega : PrintedObjectCoding.NormalizedCategory 𝗣𝗔)

def numerical (a : ℕ) : N ⟶ N := (ProgramClasses.arrow 𝗣𝗔 Ω Ω a).hom

def fromPair (a : ℕ) : nearProd N N ⟶ N := (PrintedObjectCoding.omegaProductIso 𝗣𝗔).hom ≫ numerical a

def evaluator := fromPair PrintedEvaluation.universalIndex
def parameter (a : ℕ) := numerical (PrintedEvaluation.sectionIndex a)
def tagged (a : ℕ) := fromPair a ≫ (omegaCoprodIso 𝗣𝗔).inv

def indexFormula : Graph := let R := HistoryChecker.translationGraph
  .mkSigma “i j. !R.val j i”
def translator := numerical (program indexFormula)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "Rel" => SyntacticModel.programRelation 𝗣𝗔 M

theorem numerical_relation (a : ℕ) (x y : M) : Rel (numerical a).val x y ↔ (G).val.Evalb ![(a:M),x,y] := by
  simpa [numerical,ProgramClasses.nativeGraph,KleeneComputation.programSection,numeral_eq_natCast_app] using
    ProgramClasses.arrow_relation 𝗣𝗔 Ω Ω a M x y

theorem fromPair_relation (a : ℕ) (e x y : M) :
    Rel (fromPair a).val (pair e x) y ↔ (G).val.Evalb ![(a:M),ExponentialPairing.code e x,y] := by
  rw [fromPair,comp_val,SyntacticModel.programRelation_mul]
  constructor
  · rintro ⟨w,hw,hy⟩
    rw [PrintedObjectCoding.omegaProduct_value,PrintedObjectCoding.encodeProgram_model] at hw
    obtain ⟨i,z,h,rfl⟩ := hw
    obtain ⟨rfl,rfl⟩ := (CodedObjectMembership.pair_eq_pair_iff e x i z).mp h
    exact (numerical_relation a _ y).mp hy
  · intro hy
    refine ⟨_,?_,(numerical_relation a _ y).mpr hy⟩
    rw [PrintedObjectCoding.omegaProduct_value,PrintedObjectCoding.encodeProgram_model]
    exact ⟨e,x,rfl,rfl⟩

theorem evaluator_relation (e x y : M) : Rel evaluator.val (pair e x) y ↔ (G).val.Evalb ![e,x,y] :=
  (fromPair_relation _ e x y).trans (PrintedEvaluation.universal_eval e x y)

theorem parameter_relation (a : ℕ) (e j : M) : Rel (parameter a).val e j ↔ j=specialize (a:M) e :=
  (numerical_relation _ e j).trans (PrintedEvaluation.fixedSection_eval a e j)

private theorem applied (g : N ⟶ N) (e j x y : M) (hg : ∀ z : M, Rel g.val e z ↔ z=j) :
    Rel (nearProd_map g (𝟙 N) ≫ evaluator).val (pair e x) y ↔ (G).val.Evalb ![j,x,y] := by
  rw [comp_val,SyntacticModel.programRelation_mul]
  change (∃ z : M, Rel (tensorClass 𝗣𝗔 g.val (𝟙 N : N ⟶ N).val) (pair e x) z ∧ Rel evaluator.val z y) ↔ _
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨w,t,rfl⟩ : ∃ w t : M, z=pair w t := ⟨π₁ z,π₂ z,(pair_unpair z).symm⟩
    obtain ⟨hw,ht⟩ := (PrintedObjectCoding.tensor_relation 𝗣𝗔 M _ _ e x w t).mp hz
    obtain rfl := (hg w).mp hw
    rw [id_val] at ht
    obtain rfl := ((SyntacticModel.object_relation 𝗣𝗔 M .omega x t).mp ht).2
    exact (evaluator_relation _ _ _).mp hy
  · intro hy
    refine ⟨pair j x,?_,(evaluator_relation j x y).mpr hy⟩
    apply (PrintedObjectCoding.tensor_relation 𝗣𝗔 M _ _ _ _ _ _).mpr
    refine ⟨(hg j).mpr rfl,?_⟩
    rw [id_val]
    exact (SyntacticModel.object_relation 𝗣𝗔 M .omega x x).mpr ⟨CodedObjectMembership.memberFormula_omega_eval x,rfl⟩

private theorem indexFormula_eval (e j : M) : indexFormula.val.Evalb ![e,j] ↔ j=reverseIndex e := by
  simp [indexFormula,translationGraph_eval]

end Models

private theorem indexFormula_functional : 𝗣𝗔 ⊢ functionalSentence indexFormula := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro e i j hi hj
  exact ((indexFormula_eval e i).mp hi).trans ((indexFormula_eval e j).mp hj).symm

theorem translator_relation {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e j : M) :
    SyntacticModel.programRelation 𝗣𝗔 M translator.val e j ↔ j=reverseIndex e :=
  (numerical_relation _ e j).trans ((program_eval _ indexFormula_functional e j).trans (indexFormula_eval e j))

private theorem total_of_domain (f : N ⟶ N) (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
    ∀ x : M, ∃ z : M, SyntacticModel.programRelation 𝗣𝗔 M f.val x z) : isTotal f := by
  change RestrictionCategory.rst f=𝟙 N
  apply CodedHom.ext
  rw [SyntacticPredicates.restriction_val,id_val]
  apply SyntacticPredicates.programClass_ext 𝗣𝗔
  intro M _ _ x y
  rw [SyntacticPredicates.domainClass_model,SyntacticModel.object_relation]
  have member : (CodedObjectMembership.memberFormula (objectCode N)).val.Evalb ![x] :=
    CodedObjectMembership.memberFormula_omega_eval x
  simp [h M x,member]

theorem parameter_total (a : ℕ) : isTotal (parameter a) :=
  total_of_domain _ (fun _ _ _ x => ⟨_,(parameter_relation a x _).mpr rfl⟩)

theorem translator_total : isTotal translator :=
  total_of_domain _ (fun _ _ _ x => ⟨_,(translator_relation x _).mpr rfl⟩)

theorem parameter_application (a : ℕ) : nearProd_map (parameter a) (𝟙 N) ≫ evaluator=fromPair a := by
  apply CodedHom.ext
  apply SyntacticPredicates.programClass_ext 𝗣𝗔
  intro M _ _ p y
  obtain ⟨e,x,rfl⟩ : ∃ e x : M, p=pair e x := ⟨_,_,(pair_unpair p).symm⟩
  exact (applied _ e _ x y (parameter_relation a e)).trans
    ((specialize_eval (a:M) e x y).trans (fromPair_relation a e x y).symm)

theorem translate_application : nearProd_map translator (𝟙 N) ≫ evaluator=ArithmeticDiagonalCodes.sourceTau := by
  apply CodedHom.ext
  apply SyntacticPredicates.programClass_ext 𝗣𝗔
  intro M _ _ p y
  obtain ⟨e,x,rfl⟩ : ∃ e x : M, p=pair e x := ⟨_,_,(pair_unpair p).symm⟩
  exact (applied _ e _ x y (translator_relation e)).trans
    ((EquationalParameters.reverse_at e x y).trans (ArithmeticDiagonalCodes.sourceTau_relation M e x y).symm)

theorem evaluator_isTuring : RecursionCategory.IsTuringMorphism evaluator := by
  intro V f
  obtain ⟨g,hg,he⟩ := ArithmeticDiagonalCodes.sourceTau_isTuring V f
  refine ⟨g ≫ translator,isTotal_comp hg translator_total,?_⟩
  have hp := PCategory.nearProd_comp g translator (𝟙 N) (𝟙 N)
  rw [Category.id_comp] at hp
  rw [←hp,Category.assoc,translate_application]
  exact he

theorem diagonal_application (a : ℕ) :
    parameter a ≫ diag N ≫ evaluator ≫ (omegaCoprodIso 𝗣𝗔).inv =
      partialPairing (𝟙 N) (parameter a) ≫ tagged a := by
  let g := parameter a
  have h : partialPairing (𝟙 N) g ≫ nearProd_map g (𝟙 N) = g ≫ diag N := by
    rw [PCategory.partialPairing_comp_nearProd_map,Category.id_comp,Category.comp_id]
    simpa only [Category.comp_id,PCategory.partialPairing_id_id] using (PCategory.comp_partialPairing g (𝟙 N) (𝟙 N)).symm
  calc
    _ = (g ≫ diag N) ≫ evaluator ≫ (omegaCoprodIso 𝗣𝗔).inv := (Category.assoc _ _ _).symm
    _ = (partialPairing (𝟙 N) g ≫ nearProd_map g (𝟙 N)) ≫ evaluator ≫ (omegaCoprodIso 𝗣𝗔).inv := by rw [h]
    _ = _ := by simp only [tagged,← parameter_application a,g,Category.assoc]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.SectionMorphism
