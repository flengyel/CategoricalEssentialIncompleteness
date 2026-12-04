/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalSentenceDomains

/-! # Proof search for a fixed arithmetic axiom presentation

The equational program searches for either sign of the same numeral instance.
Its soundness and domain hold in PA. Disjointness in a model determines the
returned parity at every element of that model. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.CoprodStruct
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.EquationalFixedProofSearch
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
open NamedArithmeticSignature SyntacticPredicates SyntacticLists
local notation "G" => OriginalTrace.graph
local notation "A" => EquationalArithmeticComparison.formulaAxioms
variable (d : ℕ) (Γ : Carrier)
local notation "φ" => namedAlpha G d
local notation "free" => free_variables G d
abbrev positive := NamedArithmeticProofSearch.positive ((A) Γ) (φ)
abbrev negative := NamedArithmeticProofSearch.negative ((A) Γ) (φ)

def searchRelation : FailureOfComposition.ProofSearch.Graph :=
  let P := positive d Γ
  let N := negative d Γ
  .mkSigma “x z. (!P.val x ∧ z = 2 * x + 1) ∨ (!N.val x ∧ z = 2 * x)”

def index : ℕ := EquationalParameters.program (searchRelation d Γ)

private theorem compiled_search (R : FailureOfComposition.ProofSearch.Graph) :
    Uniform 𝗣𝗔 (OriginalTrace.sectionGraph (EquationalParameters.program R))
      (eventualGraph (SyntacticSearch.searchIndex R)) :=
  UniformIndexQuotient.uniform_trans (OriginalTrace.section_comparison 𝗣𝗔 (EquationalParameters.program R))
    (ProgramClasses.reverse_uniform 𝗣𝗔 (SyntacticSearch.searchIndex R))

private theorem search_program : Uniform 𝗣𝗔 (OriginalTrace.sectionGraph (index d Γ))
    (eventualGraph (SyntacticSearch.searchIndex (searchRelation d Γ))) :=
  compiled_search (searchRelation d Γ)

def parityLift (a : ℕ) : omegaObject 𝗣𝗔 ⟶ coprod (omegaObject 𝗣𝗔) (omegaObject 𝗣𝗔) :=
  SectionMorphism.numerical a ≫ (omegaCoprodIso 𝗣𝗔).inv

abbrev lift := parityLift (index d Γ)

theorem parityLift_normalized (a : ℕ) : (PrintedObjectCoding.comparison 𝗣𝗔).map (parityLift a) =
    OriginalTrace.homEquiv 𝗣𝗔 .omega (.coproduct .omega .omega) (Quotient.mk _ a) := by
  let N := omegaObject 𝗣𝗔
  have parity : (PrintedObjectCoding.isoToOmega 𝗣𝗔 (.coproduct .omega .omega)).hom = (omegaCoprodIso 𝗣𝗔).hom := by
    change CoprodStruct.coprod_map (𝟙 N) (𝟙 N) ≫ _ = _
    rw [HasCoproducts.coprod_id, Category.id_comp]
  apply InducedCategory.hom_ext
  change (𝟙 N) ≫ (SectionMorphism.numerical a ≫ (omegaCoprodIso 𝗣𝗔).inv) ≫
    (PrintedObjectCoding.isoToOmega 𝗣𝗔 (.coproduct .omega .omega)).hom = _
  rw [parity, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem lift_normalized : (PrintedObjectCoding.comparison 𝗣𝗔).map (lift d Γ) =
    OriginalTrace.homEquiv 𝗣𝗔 .omega (.coproduct .omega .omega) (Quotient.mk _ (index d Γ)) :=
  parityLift_normalized (index d Γ)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "Θ" => ArithmeticWordSearch.thetaValue G d
local notation "Neg" => ArithmeticWordSearch.negation
local notation "Prov" => EquationalSentenceDomains.provability Γ

theorem positive_at (x : M) : (positive d Γ).val.Evalb ![x] ↔ (Prov).val.Evalb ![(Θ) x] :=
  (NamedArithmeticProofSearch.positive_eval M ((A) Γ) (φ) x).trans
    (EquationalSentenceDomains.provability_written M Γ (ArithmeticLiteralModel.thetaPoint M (φ) (free) x)).symm

theorem negative_at (x : M) : (negative d Γ).val.Evalb ![x] ↔ (Prov).val.Evalb ![Neg ((Θ) x)] := by
  let w := ArithmeticLiteralModel.thetaPoint M (φ) (free) x
  have h := (EquationalSentenceDomains.provability_written M Γ ((F 𝗣𝗔 M).map ArithmeticLiteralModel.negation w)).symm
  rw [ArithmeticLiteralModel.negation_value, ArithmeticWordSearch.converted_negation] at h
  exact (NamedArithmeticProofSearch.negative_eval_word M ((A) Γ) (φ) (free) x).trans h

theorem search_relation (x z : M) : (searchRelation d Γ).val.Evalb ![x,z] ↔
    ((Prov).val.Evalb ![(Θ) x] ∧ z = 2*x+1) ∨ ((Prov).val.Evalb ![Neg ((Θ) x)] ∧ z = 2*x) := by
  calc
    _ ↔ ((positive d Γ).val.Evalb ![x] ∧ z = 2*x+1) ∨
        ((negative d Γ).val.Evalb ![x] ∧ z = 2*x) := by simp [searchRelation]
    _ ↔ _ := or_congr (and_congr (positive_at d Γ x) Iff.rfl) (and_congr (negative_at d Γ x) Iff.rfl)

theorem graph_sound (x z : M) (hz : (OriginalTrace.sectionGraph (index d Γ)).val.Evalb ![x,z]) :
    (searchRelation d Γ).val.Evalb ![x,z] :=
  SyntacticSearch.search_sound_in_model _ x z ((SyntacticModel.uniform_model 𝗣𝗔 M (search_program d Γ) x z).mp hz)

theorem graph_domain (x : M) : (∃ z : M, (OriginalTrace.sectionGraph (index d Γ)).val.Evalb ![x,z]) ↔
    (positive d Γ).val.Evalb ![x] ∨ (negative d Γ).val.Evalb ![x] := by
  have h := (exists_congr fun z => SyntacticModel.uniform_model 𝗣𝗔 M (search_program d Γ) x z).trans
    (SyntacticSearch.search_domain_in_model (searchRelation d Γ) x)
  apply h.trans
  constructor
  · rintro ⟨z,hz⟩
    rcases (search_relation d Γ x z).mp hz with ⟨hp,_⟩ | ⟨hn,_⟩
    · exact Or.inl ((positive_at d Γ x).mpr hp)
    · exact Or.inr ((negative_at d Γ x).mpr hn)
  · rintro (hp | hn)
    · exact ⟨_,(search_relation d Γ x _).mpr (Or.inl ⟨(positive_at d Γ x).mp hp,rfl⟩)⟩
    · exact ⟨_,(search_relation d Γ x _).mpr (Or.inr ⟨(negative_at d Γ x).mp hn,rfl⟩)⟩

theorem graph_exact (sep : ∀ x : M, ¬ ((positive d Γ).val.Evalb ![x] ∧ (negative d Γ).val.Evalb ![x]))
    (x z : M) : (OriginalTrace.sectionGraph (index d Γ)).val.Evalb ![x,z] ↔ (searchRelation d Γ).val.Evalb ![x,z] := by
  refine ⟨graph_sound d Γ x z, fun hz => ?_⟩
  have casesZ := (search_relation d Γ x z).mp hz
  have dom := (graph_domain d Γ x).mpr
    (casesZ.imp (fun h => (positive_at d Γ x).mpr h.1) (fun h => (negative_at d Γ x).mpr h.1))
  obtain ⟨w, hw⟩ := dom
  have noBoth := fun (p : (Prov).val.Evalb ![(Θ) x]) (n : (Prov).val.Evalb ![Neg ((Θ) x)]) =>
    sep x ⟨(positive_at d Γ x).mpr p,(negative_at d Γ x).mpr n⟩
  have same : w = z := by
    rcases (search_relation d Γ x w).mp (graph_sound d Γ x w hw) with ⟨hp,h⟩ | ⟨hn,h⟩ <;>
      rcases casesZ with ⟨hp',h'⟩ | ⟨hn',h'⟩
    · exact h.trans h'.symm
    · exact False.elim (noBoth hp hn')
    · exact False.elim (noBoth hp' hn)
    · exact h.trans h'.symm
  exact same ▸ hw

theorem mem_lift (x : M) (y : M ⊕ M) :
    y ∈ (SyntacticModel.modelFunctor 𝗣𝗔 M).map (lift d Γ) x ↔
      ∃ z : M, (OriginalTrace.sectionGraph (index d Γ)).val.Evalb ![x,z] ∧
        y ∈ (SyntacticModel.modelFunctor 𝗣𝗔 M).map (omegaCoprodIso 𝗣𝗔).inv z := by
  rw [lift, parityLift, Functor.map_comp, mem_comp]
  refine exists_congr fun z => and_congr ?_ Iff.rfl
  exact (ArithmeticDiagonalCodes.mem_model_relation M (SectionMorphism.numerical (index d Γ)) x z).trans
    ((SectionMorphism.numerical_relation (index d Γ) x z).trans (OriginalTrace.section_eval (index d Γ) x z).symm)

end Models

def searchLaws : ArithmeticSentence :=
  let B := OriginalTrace.sectionGraph (index d Γ)
  let R := searchRelation d Γ
  let P := positive d Γ
  let N := negative d Γ
  “(∀ x z, !B.val x z → !R.val x z) ∧ (∀ x, (∃ z, !B.val x z) ↔ (!P.val x ∨ !N.val x))”

theorem search_PA : 𝗣𝗔 ⊢ searchLaws d Γ := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff, searchLaws] using And.intro (graph_sound d Γ (M := M)) (graph_domain d Γ (M := M))

theorem conditional (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (sep : ∀ x : M, ¬ ((EquationalSentenceDomains.provability Γ).val.Evalb ![ArithmeticWordSearch.thetaValue G d x] ∧
      (EquationalSentenceDomains.provability Γ).val.Evalb ![ArithmeticWordSearch.negation (ArithmeticWordSearch.thetaValue G d x)])) :
    let F := SyntacticModel.modelRangeFunctor 𝗣𝗔 M
    let s := F.toFunctor.map (lift d Γ) ≫ (F.comparison (omegaObject 𝗣𝗔) (omegaObject 𝗣𝗔)).inv
    Idem.pull s (summand0 (PartialFun.of M) (PartialFun.of M)) =
        setIdem {x : M | (EquationalSentenceDomains.provability Γ).val.Evalb ![ArithmeticWordSearch.negation (ArithmeticWordSearch.thetaValue G d x)]} ∧
      Idem.pull s (summand1 (PartialFun.of M) (PartialFun.of M)) =
        setIdem {x : M | (EquationalSentenceDomains.provability Γ).val.Evalb ![ArithmeticWordSearch.thetaValue G d x]} := by
  dsimp only
  erw [NamedArithmeticProofSearch.coproduct_comparison_inv_eq_id M, Category.comp_id]
  have hn (x : M) : ¬ ((positive d Γ).val.Evalb ![x] ∧ (negative d Γ).val.Evalb ![x]) :=
    fun h => sep x ⟨(positive_at d Γ x).mp h.1,(negative_at d Γ x).mp h.2⟩
  let l := (SyntacticModel.modelFunctor 𝗣𝗔 M).map (lift d Γ)
  have right (x : M) (h : (positive d Γ).val.Evalb ![x]) : Sum.inr x ∈ l x :=
    (mem_lift d Γ x _).mpr ⟨2*x+1, (graph_exact d Γ hn x _).mpr ((search_relation d Γ x _).mpr
      (Or.inl ⟨(positive_at d Γ x).mp h,rfl⟩)), (PartialSearchLift.mem_parity_decode_inr M _ _).mpr rfl⟩
  have left (x : M) (h : (negative d Γ).val.Evalb ![x]) : Sum.inl x ∈ l x :=
    (mem_lift d Γ x _).mpr ⟨2*x, (graph_exact d Γ hn x _).mpr ((search_relation d Γ x _).mpr
      (Or.inr ⟨(negative_at d Γ x).mp h,rfl⟩)), (PartialSearchLift.mem_parity_decode_inl M _ _).mpr rfl⟩
  have domain (x : M) (y : M ⊕ M) (hy : y ∈ l x) := (graph_domain d Γ x).mp
    (let ⟨z,hz,_⟩ := (mem_lift d Γ x y).mp hy; ⟨z,hz⟩)
  constructor
  · apply support_injective
    ext x
    rw [support_pull, support_setIdem]
    change (∃ y : M ⊕ M, y ∈ l x ∧ y ∈ support (summand0 (PartialFun.of M) (PartialFun.of M))) ↔
      (EquationalSentenceDomains.provability Γ).val.Evalb (M := M)
        ![ArithmeticWordSearch.negation (ArithmeticWordSearch.thetaValue G d x)]
    constructor
    · rintro ⟨y,hy,hs⟩
      obtain ⟨v,rfl⟩ := (PartialSearchLift.mem_support_summand0 M y).mp hs
      rcases domain x _ hy with hp | hn'
      · have impossible : (Sum.inl v : M ⊕ M) = Sum.inr x := Part.mem_unique hy (right x hp)
        cases impossible
      · exact (negative_at d Γ (M := M) x).mp hn'
    · intro h
      exact ⟨Sum.inl x, left x ((negative_at d Γ (M := M) x).mpr h),
        (PartialSearchLift.mem_support_summand0 M _).mpr ⟨x,rfl⟩⟩
  · apply support_injective
    ext x
    rw [support_pull, support_setIdem]
    change (∃ y : M ⊕ M, y ∈ l x ∧ y ∈ support (summand1 (PartialFun.of M) (PartialFun.of M))) ↔
      (EquationalSentenceDomains.provability Γ).val.Evalb (M := M) ![ArithmeticWordSearch.thetaValue G d x]
    constructor
    · rintro ⟨y,hy,hs⟩
      obtain ⟨v,rfl⟩ := (PartialSearchLift.mem_support_summand1 M y).mp hs
      rcases domain x _ hy with hp | hn'
      · exact (positive_at d Γ (M := M) x).mp hp
      · have impossible : (Sum.inr v : M ⊕ M) = Sum.inl x := Part.mem_unique hy (left x hn')
        cases impossible
    · intro h
      exact ⟨Sum.inr x, right x ((positive_at d Γ (M := M) x).mpr h),
        (PartialSearchLift.mem_support_summand1 M _).mpr ⟨x,rfl⟩⟩

end CategoricalEssentialIncompleteness.V46.EquationalFixedProofSearch
