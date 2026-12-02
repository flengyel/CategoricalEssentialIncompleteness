/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CertificateEvaluation
public import CategoricalEssentialIncompleteness.V46ArithmeticUniformIndependent

/-! # Uniform independent sentences for the two-step specialization

For the bounded computation coding of `CertificateNumbering`, specialize the
joint proof-search program of Theorem 8.6 twice through the native parameter
function of Lemma 6.1. A total morphism computes the resulting index. Its
composite with numeral substitution gives an independent sentence at each
consistent standard index.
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
open FailureOfComposition.TypedRecursionCategory FailureOfComposition.TypedNearProduct
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.CertificateIndependentSentences
open CertificateNumbering CertificateParameters NamedArithmeticSignature
open ArithmeticUniformIndependent (gamma provability)
local notation "N" => omegaObject 𝗣𝗔

def parameter (a : ℕ) : N ⟶ N := ParameterizedProgramSpecialization.program (sectionIndex a)

theorem parameter_relation {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (a : ℕ) (e n : M) : SyntacticModel.programRelation 𝗣𝗔 M (parameter a).val e n ↔
      n = specialize (a : M) e :=
  (ParameterizedProgramSpecialization.program_relation _ e n).trans
    ((least_graph _ _ _).symm.trans (section_eval a e n))

theorem parameter_value {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (a : ℕ) (e n : M) : n ∈ (SyntacticModel.modelFunctor 𝗣𝗔 M).map (parameter a) e ↔
      n = specialize (a : M) e :=
  (ArithmeticDiagonalCodes.mem_model_relation M (parameter a) e n).trans (parameter_relation a e n)

theorem parameter_total (a : ℕ) : isTotal (parameter a) := by
  apply (arrowOfIndex_isTotal_iff_proves_typedTotality 𝗣𝗔 .omega .omega _).mpr
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, typedTotalitySentence_eval]
  intro e _
  let n := specialize (a : M) e
  refine ⟨n, ?_⟩
  have hn := (parameter_relation a e n).mpr rfl
  change SyntacticModel.programRelation 𝗣𝗔 M
    (arrowOfIndex 𝗣𝗔 .omega .omega (sectionIndex a)).val e n at hn
  rw [arrowOfIndex_val, SyntacticModel.programRelation_class] at hn
  exact hn

/-- The diagonal sentence uses the syntax of the bounded computation graph. -/
def alpha : 𝚺₁.Semisentence 1 := .mkSigma
  “x. ∃ m, !graph.val !!ArithmeticDiagonalCodes.diagonalIndex x (2*m)”

abbrev namedAlpha : Formula := NamedArithmeticUnarySubstitution.namedFormula alpha.val

theorem namedAlpha_freeVariables : ∀ y, y ∈ namedAlpha.freeVariables → y = 0 :=
  NamedArithmeticUnarySubstitution.namedFormula_freeVariables alpha.val

theorem alpha_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    alpha.val.Evalb ![x] ↔ ArithmeticDiagonalCodes.alpha.val.Evalb ![x] := by
  simp [alpha, numeral_eq_natCast_app, least_graph, -KleeneComputation.graph_eval]

theorem fiber_axioms {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : ℕ) (z : M) :
    (gamma e).val.Evalb ![z] ↔ ArithmeticIndexedAxioms.sentencePredicate.val.Evalb ![z] ∧
      (ArithmeticIndexedPAEnumeration.axiomCodes.val.Evalb ![z] ∨
        ∃ y : M, graph.val.Evalb ![(e : M),z,y]) := by
  rw [ArithmeticIndexedAxioms.fiberAxioms_eval]
  simp only [least_graph]

abbrev positive := ArithmeticUniformSearch.positive provability namedAlpha
abbrev negative := ArithmeticUniformSearch.negative provability namedAlpha

private theorem provability_fiber (e z : ℕ) : provability.val.Evalb ![e,z] ↔
    (SyntacticGeneratedAxioms.literalTheoremCarrier 𝗣𝗔 variableSymbols functionSymbols
      relationSymbols bound (gamma e)).val.Evalb ![z] := by
  simpa only [natCast_nat] using
    ArithmeticIndexedProvability.printedProvability_numeral ℕ ArithmeticIndexedPAEnumeration.axiomCodes e z

private theorem positive_fiber (e n : ℕ) :
    positive.val.Evalb ![e,n] ↔ (NamedArithmeticProofSearch.positive (gamma e) namedAlpha).val.Evalb ![n] :=
  (ArithmeticUniformSearch.positive_eval ℕ provability namedAlpha e n).trans
    ((provability_fiber e _).trans (NamedArithmeticProofSearch.positive_eval ℕ (gamma e) namedAlpha n).symm)

private theorem negative_fiber (e n : ℕ) :
    negative.val.Evalb ![e,n] ↔ (NamedArithmeticProofSearch.negative (gamma e) namedAlpha).val.Evalb ![n] :=
  (ArithmeticUniformSearch.negative_eval ℕ provability namedAlpha e n).trans
    ((provability_fiber e _).trans
      (NamedArithmeticProofSearch.negative_eval_word ℕ (gamma e) namedAlpha namedAlpha_freeVariables n).symm)

private theorem fiber_disjoint (e : ℕ)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (gamma e))) (n : ℕ) :
    ¬ (positive.val.Evalb ![e,n] ∧ negative.val.Evalb ![e,n]) := by
  rintro ⟨hp,hn⟩
  apply NamedGammaEvidenceSoundness.standard_sentence_evidence_disjoint (gamma e)
    (ArithmeticIndexedPAEnumeration.fiber_extendsPA e) hc
    (NamedArithmeticFixedSubstitution.value namedAlpha n)
    (NamedArithmeticFixedSubstitution.value_sentence (M := ℕ) namedAlpha namedAlpha_freeVariables n)
  exact ⟨(NamedArithmeticProofSearch.positive_eval ℕ (gamma e) namedAlpha n).mp ((positive_fiber e n).mp hp),
    (NamedArithmeticProofSearch.negative_eval_word ℕ (gamma e) namedAlpha namedAlpha_freeVariables n).mp
      ((negative_fiber e n).mp hn)⟩

private theorem alpha_bound (e n : ℕ) (hn : ArithmeticDiagonalCodes.alpha.val.Evalb ![n]) :
    positive.val.Evalb ![e,n] := by
  have hPA : 𝗣𝗔 ⊢ (alpha.val/[(↑n : ArithmeticSemiterm Empty 0)] : ArithmeticSentence) := by
    let : 𝗥₀ ⪯ 𝗣𝗔 := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
    apply sigma_one_completeness (by simp)
    simpa [models_iff] using (alpha_iff n).mpr hn
  apply (positive_fiber e n).mpr
  apply (NamedArithmeticProofSearch.positive_eval ℕ (gamma e) namedAlpha n).mpr
  exact NamedArithmeticDiagonalBounds.instance_theorem_of_axioms_admissible (gamma e)
    (ArithmeticNamedAxiomComparison.axiomsAdmissible_PA _ (ArithmeticIndexedPAEnumeration.fiber_extendsPA e))
    alpha.val n hPA

private theorem beta_bound (e n : ℕ) (hn : ArithmeticDiagonalCodes.beta.val.Evalb ![n]) :
    negative.val.Evalb ![e,n] := by
  have hPA : 𝗣𝗔 ⊢ ∼(alpha.val/[(↑n : ArithmeticSemiterm Empty 0)] : ArithmeticSentence) := by
    have hhist := ArithmeticDiagonalCodes.beta_numeral_refutes_alpha n hn
    apply complete.{0} 𝗣𝗔
    intro M _ _
    have h := consequence_iff.mp (Theory.Proof.sound hhist) M inferInstance
    rw [Semantics.Not.models_not, ClassicalPrograms.numeralInstance_eval] at h ⊢
    exact fun ha => h ((alpha_iff _).mp ha)
  apply (negative_fiber e n).mpr
  apply (NamedArithmeticProofSearch.negative_literal_refutation ℕ (gamma e) namedAlpha
    namedAlpha_freeVariables n).mpr
  exact NamedArithmeticDiagonalBounds.instance_refutation_of_axioms_admissible (gamma e)
    (ArithmeticNamedAxiomComparison.axiomsAdmissible_PA _ (ArithmeticIndexedPAEnumeration.fiber_extendsPA e))
    alpha.val n hPA

def searchIndex : ℕ := ArithmeticUniformSearch.index positive negative

private theorem application_at {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (g : N ⟶ N) (e n x y : M) (hg : ∀ w : M,
      SyntacticModel.programRelation 𝗣𝗔 M g.val e w ↔ w = n) :
    SyntacticModel.programRelation 𝗣𝗔 M
        (nearProd_map g (𝟙 N) ≫ ArithmeticDiagonalCodes.sourceTau).val (pair e x) y ↔
      UniformTrace.graph.val.Evalb ![n,x,y] := by
  rw [comp_val, SyntacticModel.programRelation_mul]
  change (∃ z : M, SyntacticModel.programRelation 𝗣𝗔 M
    (tensorClass 𝗣𝗔 g.val (𝟙 N : N ⟶ N).val) (pair e x) z ∧
    SyntacticModel.programRelation 𝗣𝗔 M ArithmeticDiagonalCodes.sourceTau.val z y) ↔ _
  constructor
  · rintro ⟨z, hz, hy⟩
    obtain ⟨w, t, rfl⟩ : ∃ w t : M, z = pair w t := ⟨_, _, (pair_unpair z).symm⟩
    obtain ⟨hw, ht⟩ := (PrintedObjectCoding.tensor_relation 𝗣𝗔 M _ _ e x w t).mp hz
    obtain rfl := (hg w).mp hw
    rw [id_val] at ht
    obtain rfl := ((SyntacticModel.object_relation 𝗣𝗔 M .omega x t).mp ht).2
    exact (ArithmeticDiagonalCodes.sourceTau_relation M _ _ _).mp hy
  · intro hy
    refine ⟨pair n x, ?_, (ArithmeticDiagonalCodes.sourceTau_relation M n x y).mpr hy⟩
    apply (PrintedObjectCoding.tensor_relation 𝗣𝗔 M _ _ _ _ _ _).mpr
    refine ⟨(hg n).mpr rfl, ?_⟩
    rw [id_val]
    exact (SyntacticModel.object_relation 𝗣𝗔 M .omega x x).mpr
      ⟨CodedObjectMembership.memberFormula_omega_eval x, rfl⟩

theorem parameter_application (a : ℕ) :
    nearProd_map (parameter a) (𝟙 N) ≫ ArithmeticDiagonalCodes.sourceTau =
      (PrintedObjectCoding.omegaProductIso 𝗣𝗔).hom ≫ ParameterizedProgramSpecialization.program a := by
  rw [← ParameterizedProgramSpecialization.application a]
  apply CodedHom.ext
  apply SyntacticPredicates.programClass_ext 𝗣𝗔
  intro M _ _ p y
  obtain ⟨e, x, rfl⟩ : ∃ e x : M, p = pair e x := ⟨_, _, (pair_unpair p).symm⟩
  exact (application_at _ e _ x y (parameter_relation a e)).trans
    ((specialize_eval (a : M) e x y).trans ((UniformTrace.specialize_eval (a : M) e x y).symm.trans
      (application_at _ e _ x y (ParameterizedProgramSpecialization.relation a e)).symm))

theorem search_application :
    nearProd_map (parameter searchIndex) (𝟙 N) ≫ ArithmeticDiagonalCodes.sourceTau ≫
      (omegaCoprodIso 𝗣𝗔).inv = ArithmeticUniformSearch.lift positive negative :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (omegaCoprodIso 𝗣𝗔).inv) (parameter_application searchIndex)).trans
      (Category.assoc _ _ _))

theorem diagonal_equation :
    parameter searchIndex ≫ diag N ≫ ArithmeticDiagonalCodes.sourceTau ≫ (omegaCoprodIso 𝗣𝗔).inv =
      partialPairing (𝟙 N) (parameter searchIndex) ≫ ArithmeticUniformSearch.lift positive negative := by
  let g := parameter searchIndex
  have he : partialPairing (𝟙 N) g ≫ nearProd_map g (𝟙 N) = g ≫ diag N := by
    rw [CategoryTheory.PCategory.partialPairing_comp_nearProd_map, Category.id_comp, Category.comp_id]
    simpa only [Category.comp_id, CategoryTheory.PCategory.partialPairing_id_id] using
      (CategoryTheory.PCategory.comp_partialPairing g (𝟙 N) (𝟙 N)).symm
  rw [← search_application, ← Category.assoc (partialPairing (𝟙 _) g), he, Category.assoc]

def sentenceMorphism : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence :=
  ArithmeticUniformSearch.sentenceFromTotal (parameter searchIndex) (parameter_total searchIndex)
    namedAlpha namedAlpha_freeVariables

theorem sentence_value (e : ℕ) :
    ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map sentenceMorphism
      (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val =
        NamedArithmeticFixedSubstitution.value namedAlpha
          (specialize searchIndex e) := by
  have hn := (parameter_value (M := ℕ) searchIndex e (specialize searchIndex e)).mpr
    (by rw [natCast_nat])
  exact ArithmeticUniformSearch.sentenceFromTotal_value ℕ (parameter searchIndex)
    (parameter_total searchIndex) namedAlpha namedAlpha_freeVariables e (specialize searchIndex e) hn

private theorem searchSection {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (e x z : M) : UniformTrace.graph.val.Evalb ![specialize (searchIndex : M) e,x,z] ↔
      (eventualGraph searchIndex).val.Evalb ![ExponentialPairing.code e x,z] := by
  rw [specialize_eval]
  simpa only [numeral_eq_natCast_app] using
    (canonicalPartrecGraphFormula_eval_iff_eventualGraph (M := M)
      searchIndex (ExponentialPairing.code e x) z)

theorem avoids (e : ℕ) (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (gamma e))) :
    ¬ positive.val.Evalb ![e,specialize searchIndex e] ∧
      ¬ negative.val.Evalb ![e,specialize searchIndex e] := by
  let n := specialize searchIndex e
  have hd := fiber_disjoint e hc
  have hr (z : ℕ) : UniformTrace.graph.val.Evalb ![n,n,z] ↔
      (positive.val.Evalb ![e,n] ∧ z = 2*n+1) ∨ (negative.val.Evalb ![e,n] ∧ z = 2*n) := by
    have hs := (searchSection e n z).trans
      ((ArithmeticUniformSearch.search_exact_at positive negative e hd n z).trans
        (ArithmeticUniformSearch.reversedRelation_eval positive negative e n z))
    simpa only [n, natCast_nat] using hs
  constructor
  · intro hp
    apply hd n ⟨hp, beta_bound e n ?_⟩
    exact (ArithmeticDiagonalCodes.beta_eval n).mpr ⟨n,
      (ArithmeticDiagonalCodes.diagonal_graph n _).mpr ((hr _).mpr (Or.inl ⟨hp, rfl⟩))⟩
  · intro hn
    apply hd n ⟨alpha_bound e n ?_, hn⟩
    exact (ArithmeticDiagonalCodes.alpha_eval n).mpr ⟨n,
      (ArithmeticDiagonalCodes.diagonal_graph n _).mpr ((hr _).mpr (Or.inr ⟨hn, rfl⟩))⟩

/-- One morphism gives the literal diagonal sentence with code Θ(s(a,e)) at every index.
At each consistent index both derivations are excluded. -/
theorem independent_sentences :
    ∃ q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence,
      (∀ e : ℕ, ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map q
        (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val =
          NamedArithmeticFixedSubstitution.value namedAlpha
            (specialize searchIndex e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (gamma e)) →
        let φ := NamedArithmeticDiagonalBounds.instanceFormula alpha.val
          (specialize searchIndex e)
        φ.freeVariables = [] ∧
          formulaCode φ = ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map q
            (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (gamma e) φ ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (gamma e) (.neg φ) := by
  refine ⟨sentenceMorphism, sentence_value, ?_⟩
  intro e hc
  let n := specialize searchIndex e
  obtain ⟨hp, hn⟩ := avoids e hc
  have h := NamedArithmeticDiagonalBounds.standard_instance_result alpha.val n
  refine ⟨h.2, h.1.symm.trans (sentence_value e).symm, ?_, ?_⟩
  · intro hφ
    exact hp ((positive_fiber e n).mpr
      (ArithmeticInternalComparison.native_instance_positive (gamma e) alpha.val n hφ))
  · intro hφ
    exact hn ((negative_fiber e n).mpr
      (ArithmeticInternalComparison.native_instance_negative (gamma e) alpha.val n hφ))

end CategoricalEssentialIncompleteness.V46.CertificateIndependentSentences
