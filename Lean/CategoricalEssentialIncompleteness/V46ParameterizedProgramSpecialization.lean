/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticDiagonalCodesTuring

/-! # Specialization of a program on a pair of numerical inputs

The total parameter morphism computes the index of the given program with its first
input fixed. Composing with the universal morphism recovers the program on its pair
of inputs in the exponential coding of Lemma 6.1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoryTheory.PCategoryStruct
open FailureOfComposition FailureOfComposition.ProgramGraph FailureOfComposition.ProofSearch
open FailureOfComposition.ConcreteEvaluator FailureOfComposition.TypedProgramCategory
open FailureOfComposition.TypedRecursionCategory FailureOfComposition.TypedTuringMorphism
open FailureOfComposition.TypedNearProduct
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.ParameterizedProgramSpecialization
local notation "N" => omegaObject 𝗣𝗔

def program (a : ℕ) : N ⟶ N := arrowOfIndex 𝗣𝗔 .omega .omega a

def morphism (a : ℕ) : N ⟶ N := program (UniformTrace.specializerSectionIndex a)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺₁) inferInstance

theorem program_relation (a : ℕ) (x y : M) :
    SyntacticModel.programRelation 𝗣𝗔 M (program a).val x y ↔
      UniformTrace.graph.val.Evalb ![(a : M),x,y] := by
  rw [program, arrowOfIndex_val, SyntacticModel.programRelation_class, eventualGraph_normalizeIndex_eval]
  simp only [CodedObjectMembership.memberFormula_omega_eval, true_and, and_true]
  have h := canonicalPartrecGraphFormula_eval_iff_eventualGraph (M := M) a x y
  simp only [numeral_eq_natCast_app] at h
  exact h.symm

theorem relation (a : ℕ) (e n : M) :
    SyntacticModel.programRelation 𝗣𝗔 M (morphism a).val e n ↔
      n = UniformTrace.specialize (a : M) e :=
  (program_relation _ e n).trans (UniformTrace.specializerSection_eval a e n)

theorem value (a : ℕ) (e n : M) :
    n ∈ (SyntacticModel.modelFunctor 𝗣𝗔 M).map (morphism a) e ↔
      n = UniformTrace.specialize (a : M) e :=
  (ArithmeticDiagonalCodes.mem_model_relation M (morphism a) e n).trans (relation a e n)

private theorem input_relation (a : ℕ) (e x y : M) :
    SyntacticModel.programRelation 𝗣𝗔 M
      ((PrintedObjectCoding.omegaProductIso 𝗣𝗔).hom ≫ program a).val (pair e x) y ↔
      UniformTrace.graph.val.Evalb ![(a : M),ExponentialPairing.code e x,y] := by
  rw [comp_val, SyntacticModel.programRelation_mul]
  constructor
  · rintro ⟨z, hz, hy⟩
    rw [PrintedObjectCoding.omegaProduct_value, PrintedObjectCoding.encodeProgram_model] at hz
    obtain ⟨e', x', he, hz⟩ := hz
    obtain ⟨rfl, rfl⟩ := (CodedObjectMembership.pair_eq_pair_iff e x e' x').mp he
    subst z
    exact (program_relation a _ _).mp hy
  · intro h
    refine ⟨ExponentialPairing.code e x, ?_, (program_relation a _ _).mpr h⟩
    rw [PrintedObjectCoding.omegaProduct_value, PrintedObjectCoding.encodeProgram_model]
    exact ⟨e,x,rfl,rfl⟩

end Models

theorem total (a : ℕ) : isTotal (morphism a) := by
  apply (arrowOfIndex_isTotal_iff_proves_typedTotality 𝗣𝗔 .omega .omega _).mpr
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, typedTotalitySentence_eval]
  intro e _
  let n := UniformTrace.specialize (a : M) e
  refine ⟨n, ?_⟩
  have h := (relation a e n).mpr rfl
  change SyntacticModel.programRelation 𝗣𝗔 M
    (arrowOfIndex 𝗣𝗔 .omega .omega (UniformTrace.specializerSectionIndex a)).val e n at h
  rw [arrowOfIndex_val, SyntacticModel.programRelation_class] at h
  exact h

/-- The equality holds in the syntactic category and hence at all its model interpretations. -/
theorem application (a : ℕ) :
    nearProd_map (morphism a) (𝟙 N) ≫ ArithmeticDiagonalCodes.sourceTau =
      (PrintedObjectCoding.omegaProductIso 𝗣𝗔).hom ≫ program a := by
  apply CodedHom.ext
  apply SyntacticPredicates.programClass_ext 𝗣𝗔
  intro M _ _ input y
  obtain ⟨e,x,rfl⟩ : ∃ e x : M, input = pair e x := ⟨π₁ input,π₂ input,(pair_unpair input).symm⟩
  rw [input_relation, comp_val, SyntacticModel.programRelation_mul, ← UniformTrace.specialize_eval]
  change (∃ z : M, SyntacticModel.programRelation 𝗣𝗔 M
    (tensorClass 𝗣𝗔 (morphism a).val (𝟙 N : N ⟶ N).val) (pair e x) z ∧
    SyntacticModel.programRelation 𝗣𝗔 M ArithmeticDiagonalCodes.sourceTau.val z y) ↔ _
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨n,t,rfl⟩ : ∃ n t : M, z = pair n t := ⟨π₁ z,π₂ z,(pair_unpair z).symm⟩
    obtain ⟨hn,ht⟩ := (PrintedObjectCoding.tensor_relation 𝗣𝗔 M _ _ e x n t).mp hz
    have he := (relation a e n).mp hn
    rw [id_val] at ht
    have ht' := ((SyntacticModel.object_relation 𝗣𝗔 M .omega x t).mp ht).2
    subst n
    subst t
    exact (ArithmeticDiagonalCodes.sourceTau_relation M _ _ _).mp hy
  · intro h
    refine ⟨pair (UniformTrace.specialize (a : M) e) x, ?_,
      (ArithmeticDiagonalCodes.sourceTau_relation M _ _ _).mpr h⟩
    apply (PrintedObjectCoding.tensor_relation 𝗣𝗔 M _ _ _ _ _ _).mpr
    refine ⟨(relation a e _).mpr rfl, ?_⟩
    rw [id_val]
    exact (SyntacticModel.object_relation 𝗣𝗔 M .omega x x).mpr
      ⟨CodedObjectMembership.memberFormula_omega_eval x, rfl⟩

end CategoricalEssentialIncompleteness.V46.ParameterizedProgramSpecialization
