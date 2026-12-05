/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordSelector
public import CategoricalEssentialIncompleteness.V46ArithmeticSignedSplitGenerators
public import CategoricalEssentialIncompleteness.V46SignedPredicateConsistency
public import CategoricalEssentialIncompleteness.V46SignedConsistencyFromLists
public import CategoricalEssentialIncompleteness.V46SyntacticListsTotal
public import CategoricalEssentialIncompleteness.V46RestrictionSubobjectRanges

/-! # The signed theory of the equational self-input diagonal

Lemma 8.9 uses the two summand domains of the equational evaluator.
Its interpretation in every model of PA fixes the predicates used in
the internal induction of Appendix E.3. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.Limits
open CategoryTheory.CoprodStruct CategoryTheory.HasCoproducts
open FailureOfComposition FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.EquationalSignedTheory
open SyntacticPredicates KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds

local notation "N" => omegaObject 𝗣𝗔
local notation "τ" => SectionMorphism.evaluator
local notation "ζ" => Iso.symm (omegaCoprodIso 𝗣𝗔)
abbrev evenDomain : Idem (omegaObject 𝗣𝗔) := diagonal0 τ ζ
abbrev oddDomain : Idem (omegaObject 𝗣𝗔) := diagonal1 τ ζ

abbrev number : TotalSplit 𝗣𝗔 := ⟨(splittingInclusion (C := CodedProgramCategory 𝗣𝗔)).obj N⟩

theorem inverses : RestrictionSubobjects.MonoInverses (SplitObject (CodedProgramCategory 𝗣𝗔)) :=
  fun m => totalSplit_mono_partial_inverse 𝗣𝗔 m

def splitSubobject (i : Idem N) : Subobject number :=
  (RestrictionSubobjects.orderIso inverses number).symm (SplitObject.includedIdem i)

theorem split_domain (i : Idem N) : RestrictionSubobjects.domain inverses (splitSubobject i) =
    SplitObject.includedIdem i :=
  (RestrictionSubobjects.orderIso inverses number).apply_symm_apply _

abbrev splitCarrier (i : Idem N) : TotalSplit 𝗣𝗔 := ⟨⟨N, i⟩⟩

/-- The inclusion of the splitting object of an idempotent on the number object. -/
def splittingMono (i : Idem N) : splitCarrier i ⟶ number :=
  ⟨⟨i.hom, i.idem, Category.comp_id _⟩, SplitObject.Hom.ext i.restriction⟩

instance splittingMono_mono (i : Idem N) : Mono (splittingMono i) := by
  constructor
  intro W f g h
  apply WideSubcategory.hom_ext
  apply SplitObject.Hom.ext
  exact f.hom.target.symm.trans ((congrArg (fun k => k.hom.hom) h).trans g.hom.target)

theorem splitSubobject_mk (i : Idem N) : Subobject.mk (splittingMono i) = splitSubobject i := by
  apply RestrictionSubobjects.domain_injective inverses
  rw [← imageSubobject_mono (splittingMono i), RestrictionSubobjects.domain_image, split_domain]
  apply SplitObject.baseIdem_injective
  exact Ranges.of_idem i

def splittingIso (i : Idem N) : (splitSubobject i : TotalSplit 𝗣𝗔) ≅ splitCarrier i :=
  Subobject.isoOfMkEqMk (splitSubobject i).arrow (splittingMono i)
    (by rw [Subobject.mk_arrow, splitSubobject_mk])

theorem inseparable (hPA : Entailment.Consistent 𝗣𝗔) :
    Inseparable (SplitObject.includedIdem evenDomain) (SplitObject.includedIdem oddDomain) :=
  SplitObject.inclusion_inseparable
    (SyntacticModel.syntactic_pair_inseparable_v46 𝗣𝗔 hPA τ SectionMorphism.evaluator_isTuring ζ)

theorem split_inseparable (hPA : Entailment.Consistent 𝗣𝗔) :
    SubobjectInseparable (splitSubobject evenDomain) (splitSubobject oddDomain) := by
  apply (RestrictionSubobjects.inseparable_iff inverses _ _).mp
  rw [split_domain,split_domain]
  exact inseparable hPA

def presentation : NullaryPresentations number :=
  TwoSortedSyntaxRules.nullaryFromLists (SyntacticLists.totalStableListAlgebra 𝗣𝗔)
    number (ConcreteDecidableVariables.total 𝗣𝗔 number)

def theory := SignedFirstOrder.theory presentation (splitSubobject evenDomain) (splitSubobject oddDomain)

/-- Each nonlogical axiom leaf carries an index in the indicated diagonal domain. -/
def axiomSummands :
    ((SignedFirstOrder.axioms presentation (splitSubobject evenDomain) (splitSubobject oddDomain)) : TotalSplit 𝗣𝗔) ≅
      splitCarrier evenDomain ⨿ splitCarrier oddDomain :=
  FiniteSupportConsistency.signedAxiomIso presentation _ _ ≪≫ coprod.mapIso (splittingIso _) (splittingIso _)

theorem signed_theory (hPA : Entailment.Consistent 𝗣𝗔) :
    Inseparable (SplitObject.includedIdem evenDomain) (SplitObject.includedIdem oddDomain) ∧
    (presentation.presentation number).Consistent theory.val ∧
      (presentation.presentation number).EssentiallyIncomplete theory := by
  have hi := split_inseparable hPA
  have h := SignedFirstOrder.consistent_and_essential_incomplete_iff
    (SyntacticLists.totalStableListAlgebra 𝗣𝗔) number (ConcreteDecidableVariables.total 𝗣𝗔 number)
    (ConcreteDecidableVariables.total 𝗣𝗔 number) (splitSubobject evenDomain) (splitSubobject oddDomain) hi.1
  exact ⟨inseparable hPA,h.1,h.2.mpr hi⟩

variable (G : 𝚺₁.Semisentence 3) (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G)
variable (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d)

section Models
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "F" => SyntacticModel.modelFunctor 𝗣𝗔 M

private theorem diagonal_eq : PCategoryStruct.diag N ≫ τ ≫ (ζ).hom = SectionMorphism.parityDiagonal :=
  (Category.assoc _ _ _).symm

include agree hd in
theorem model_even : (SyntacticModel.modelRangeFunctor 𝗣𝗔 M).mapIdem evenDomain =
    setIdem {x : M | (alpha G d).val.Evalb ![x]} := by
  change (SyntacticModel.modelRangeFunctor 𝗣𝗔 M).mapIdem
    (Idem.pull (PCategoryStruct.diag N ≫ τ ≫ (ζ).hom) (summand0 N N)) = _
  rw [diagonal_eq,RangeFunctor.map_pull,ArithmeticDiagonalCodes.model_summand0]
  apply support_injective
  ext x
  rw [support_pull,support_setIdem]
  change (∃ z : M ⊕ M, z ∈ (F).map SectionMorphism.parityDiagonal x ∧ z ∈ support
    (summand0 (PartialFun.of M) (PartialFun.of M))) ↔ (alpha G d).val.Evalb (M := M) ![x]
  rw [← SectionMorphism.even_domain (M := M) G agree d hd x]
  simp only [PartialSearchLift.mem_support_summand0]
  exact ⟨fun ⟨z,hz,m,he⟩ => ⟨m,he ▸ hz⟩, fun ⟨m,hm⟩ => ⟨Sum.inl m,hm,m,rfl⟩⟩

include agree hd in
theorem model_odd : (SyntacticModel.modelRangeFunctor 𝗣𝗔 M).mapIdem oddDomain =
    setIdem {x : M | (beta G d).val.Evalb ![x]} := by
  change (SyntacticModel.modelRangeFunctor 𝗣𝗔 M).mapIdem
    (Idem.pull (PCategoryStruct.diag N ≫ τ ≫ (ζ).hom) (summand1 N N)) = _
  rw [diagonal_eq,RangeFunctor.map_pull,ArithmeticDiagonalCodes.model_summand1]
  apply support_injective
  ext x
  rw [support_pull,support_setIdem]
  change (∃ z : M ⊕ M, z ∈ (F).map SectionMorphism.parityDiagonal x ∧ z ∈ support
    (summand1 (PartialFun.of M) (PartialFun.of M))) ↔ (beta G d).val.Evalb (M := M) ![x]
  rw [← SectionMorphism.odd_domain (M := M) G agree d hd x]
  simp only [PartialSearchLift.mem_support_summand1]
  exact ⟨fun ⟨z,hz,m,he⟩ => ⟨m,he ▸ hz⟩, fun ⟨m,hm⟩ => ⟨Sum.inr m,hm,m,rfl⟩⟩

end Models

include agree hd in
theorem predicate_even : predicateIdem 𝗣𝗔 (alpha G d) = evenDomain :=
  ArithmeticDiagonalSplitting.predicateIdem_eq_of_models _ _ (model_even G agree d hd)

include agree hd in
theorem predicate_odd : predicateIdem 𝗣𝗔 (beta G d) = oddDomain :=
  ArithmeticDiagonalSplitting.predicateIdem_eq_of_models _ _ (model_odd G agree d hd)

include agree hd in
theorem splitting_objects :
    interpretedObject 𝗣𝗔 (alpha G d) = splitCarrier evenDomain ∧
    interpretedObject 𝗣𝗔 (beta G d) = splitCarrier oddDomain :=
  ⟨congrArg splitCarrier (predicate_even G agree d hd), congrArg splitCarrier (predicate_odd G agree d hd)⟩

include agree hd in
theorem splitting_inclusions :
    ((realization 𝗣𝗔).map (ArithmeticSignedAtoms.numberInclusion (alpha G d))).hom.hom = evenDomain.hom ∧
    ((realization 𝗣𝗔).map (ArithmeticSignedAtoms.numberInclusion (beta G d))).hom.hom = oddDomain.hom := by
  rw [ArithmeticSignedSplitGenerators.inclusion_underlying,ArithmeticSignedSplitGenerators.inclusion_underlying,
    predicate_even G agree d hd,predicate_odd G agree d hd]
  exact ⟨rfl,rfl⟩

local notation "Num" => (PrintedObjectCoding.Number : PredicateCategory 𝗣𝗔)
variable {V : PredicateCategory 𝗣𝗔}
variable (S : CategoricalSyntax V (fun _ => ⊥_ (PredicateCategory 𝗣𝗔)) (fun _ => Num) 0)

include agree in
theorem consistency_PA :
    𝗣𝗔 ⊢ SignedPredicateConsistency.consistencySentence (alpha G d) (beta G d) S :=
  SignedPredicateConsistency.consistency_PA _ _ S (disjoint_PA G d (ArithmeticWordSelector.functional_PA G agree))

section PredicateTheory
variable (F : NullaryPresentations V)
local notation "S₀" => F.syntaxData Num
local notation "a₀" => Subobject.mk (ArithmeticSignedAtoms.numberInclusion (alpha G d))
local notation "a₁" => Subobject.mk (ArithmeticSignedAtoms.numberInclusion (beta G d))
local notation "Ax" => SignedPredicateConsistency.axioms (alpha G d) (beta G d) (S₀)
local notation "Q" => SyntacticDerivation.derivationAlgebra 𝗣𝗔
  (SignedPredicateConsistency.rules (alpha G d) (beta G d) (S₀))

theorem signed_derivation_image :
    (SignedFirstOrder.theory F (a₀) (a₁)).val = imageSubobject (pullback.snd (Q).a.hom (S₀).sentenceInclusion) := by
  have ha : imageSubobject (Ax) = SignedFirstOrder.axioms F (a₀) (a₁) := by
    rw [SignedFirstOrder.axioms, SubobjectImagePresentations.exists_mk, SubobjectImagePresentations.exists_mk]
    exact PresentationLemmas.image_copair _ _
  change FirstOrderReflection.generated (F.proofs Num) (SignedFirstOrder.axioms F (a₀) (a₁)) = _
  rw [← ha, ArithmeticSignedTheoryTruth.generated_eq_canonical (S₀) (F.proofs Num) (F.initial Num)]
  exact (ArithmeticSignedTheoryTruth.presentation_image_comparison (S₀) (Ax)).symm

include agree in
/-- The internal word induction proves consistency of the generated sentence
subobject for the same even and odd predicates. -/
theorem predicate_signed_consistent :
    (F.presentation Num).Consistent (SignedFirstOrder.theory F (a₀) (a₁)).val := by
  let I := imageSubobject (Q).a.hom
  have hf : I ⊓ (Subobject.pullback (S₀).negationConstructor).obj I = ⊥ :=
    PredicateImageConsistency.image_consistent 𝗣𝗔 (Q).a.hom (S₀).negationConstructor
      (fun M _ _ p q => SignedPredicateConsistency.no_contradictory_derivations
        (alpha G d) (beta G d) (S₀) M (output_disjoint G d (ArithmeticWordSelector.functional_PA G agree)) p q)
  have hn : (Subobject.pullback (S₀).sentenceNegation).obj ((Subobject.pullback (S₀).sentenceInclusion).obj I) =
      (Subobject.pullback (S₀).sentenceInclusion).obj ((Subobject.pullback (S₀).negationConstructor).obj I) := by
    rw [← Subobject.pullback_comp, (S₀).sentenceNegation_inclusion, Subobject.pullback_comp]
  change (SignedFirstOrder.theory F (a₀) (a₁)).val ⊓
    (Subobject.pullback (S₀).sentenceNegation).obj (SignedFirstOrder.theory F (a₀) (a₁)).val = ⊥
  rw [signed_derivation_image, sentenceImage_subobject, hn, ← Subobject.inf_pullback, hf,
    PresentationLemmas.pullback_bot]

end PredicateTheory

end CategoricalEssentialIncompleteness.V46.EquationalSignedTheory
