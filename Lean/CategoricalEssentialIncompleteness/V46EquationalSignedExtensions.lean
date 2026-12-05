/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalSignedTheory
public import CategoricalEssentialIncompleteness.V46ArithmeticAssociatedStructure
public import CategoricalEssentialIncompleteness.V46AssociatedIncompleteness
public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedFibersNumerals

/-! # Extensions of the signed theory of the equational diagonal

The point in Corollary 8.10 is the universal closure of reflexivity at
variable zero. Its factorization through the signed theory gives a point
of each extension by composing with the inclusion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.EquationalSignedTheory
open SyntacticPredicates

local notation "P" => presentation.presentation number
local notation "S" => presentation.syntaxData number
local notation "θ" => NullaryInterpretation.atomSentence (S)
local notation "ν" => CategoricalSyntax.sentenceNegation (S)

def variableZero : ⊤_ (TotalSplit 𝗣𝗔) ⟶ number := ArithmeticIndexedFibers.numeral 0

def equalitySentence : ⊤_ (TotalSplit 𝗣𝗔) ⟶ (S).sentenceObject :=
  GeneralizedReflexivity.sentence (S) variableZero

theorem equality_factors (U : (P).Theories) :
    ∃ p : ⊤_ (TotalSplit 𝗣𝗔) ⟶ (U.val : TotalSplit 𝗣𝗔), p ≫ U.val.arrow = equalitySentence := by
  apply GeneralizedReflexivity.factors (S).logicalAxioms (S).sentenceInclusion
    (S).quantifierConstructor (S).implicationConstructor (P).proofs variableZero
    (GeneralizedReflexivity.instanceLabel (S) variableZero) equalitySentence _ U
  simp only [GeneralizedReflexivity.instanceLabel_formula, equalitySentence,
    GeneralizedReflexivity.sentence_inclusion, GeneralizedReflexivity.formula]

def signedPoint : ⊤_ (TotalSplit 𝗣𝗔) ⟶ (theory.val : TotalSplit 𝗣𝗔) :=
  (equality_factors theory).choose

theorem signedPoint_over : signedPoint ≫ theory.val.arrow = equalitySentence :=
  (equality_factors theory).choose_spec

variable (U : (P).Theories) (i : theory.val ≤ U.val)

def extensionPoint : ⊤_ (TotalSplit 𝗣𝗔) ⟶ (U.val : TotalSplit 𝗣𝗔) :=
  signedPoint ≫ Subobject.ofLE _ _ i

theorem extensionPoint_over : extensionPoint U i ≫ U.val.arrow = equalitySentence := by
  rw [extensionPoint, Category.assoc, Subobject.ofLE_arrow, signedPoint_over]

def sliceProofs (B : TotalSplit 𝗣𝗔) : AssociatedClosedTheories.SliceProofs (P) B :=
  fun _ => SyntacticSliceDerivations.algebra 𝗣𝗔 _

def sliceInitial (B : TotalSplit 𝗣𝗔) (A : Subobject (constantFamily B (S).sentenceObject)) :
    IsInitial (sliceProofs B A) := SyntacticSliceDerivations.initial 𝗣𝗔 _

include i in
theorem extension_inseparable (hPA : Entailment.Consistent 𝗣𝗔) (hc : (P).Consistent U.val) :
    SubobjectInseparable U.val ((Subobject.pullback (ν)).obj U.val) := by
  have bounds := SignedFirstOrder.atomic_bounds presentation (splitSubobject evenDomain) (splitSubobject oddDomain)
  exact AssociatedCategory.extension_inseparable _ _ (split_inseparable hPA) (θ) (ν)
    theory.val U.val bounds.1 bounds.2 i hc

include i in
theorem extension_essentially_incomplete (hPA : Entailment.Consistent 𝗣𝗔)
    (hc : (P).Consistent U.val) :
    AssociatedClosedTheories.EssentiallyIncomplete (P) (U.val : TotalSplit 𝗣𝗔)
      (sliceProofs _) (AssociatedClosedTheories.constantTheory (P) _ (sliceProofs _) (sliceInitial _) U) := by
  have bounds := SignedFirstOrder.atomic_bounds presentation (splitSubobject evenDomain) (splitSubobject oddDomain)
  apply (AssociatedClosedTheories.essential_incomplete_iff (P) _ (sliceProofs _) (sliceInitial _)
    (extensionPoint U i) CategoryTheory.Limits.terminalIsTerminal U hc).mp
  exact AssociatedCategory.essential_incomplete_of_reduction (P) _ _ (split_inseparable hPA)
    (θ) theory.val bounds.1 bounds.2 U i hc

local notation "Ambient" => ArithmeticAssociatedStructure.Ambient
local instance : PCategoryStruct Ambient := SplitObject.productData
local instance : PCategory Ambient := SplitObject.productLaws
local instance : RestrictionCategory Ambient := ArithmeticAssociatedStructure.actualRestriction

def constantData := CompatiblePartialSlices.constantData
  (ρ := ArithmeticAssociatedStructure.actualRestriction) ArithmeticAssociatedStructure.restriction_eq
  ArithmeticAssociatedStructure.inverses (extensionPoint U i) CategoryTheory.Limits.terminalIsTerminal

def decision (hc : (P).Consistent U.val) :=
  BooleanPartialDecision.decision ArithmeticAssociatedStructure.inverses U.val
    ((Subobject.pullback (ν)).obj U.val) hc

theorem decision_values (hc : (P).Consistent U.val) :
    let K := (constantData U i).val
    let b := (Subobject.pullback (ν)).obj U.val
    (K.map U.val.arrow.hom ≫ K.map (decision U hc) =
      K.map (Two.constant (U.val : TotalSplit 𝗣𝗔) true).hom) ∧
    (K.map b.arrow.hom ≫ K.map (decision U hc) =
      K.map (Two.constant (b : TotalSplit 𝗣𝗔) false).hom) := by
  let K := (constantData U i).val
  let b := (Subobject.pullback (ν)).obj U.val
  have positive : U.val.arrow.hom ≫ decision U hc = (Two.constant (U.val : TotalSplit 𝗣𝗔) true).hom :=
    BooleanPartialDecision.positive_value ArithmeticAssociatedStructure.inverses U.val b hc
  have negative : b.arrow.hom ≫ decision U hc = (Two.constant (b : TotalSplit 𝗣𝗔) false).hom :=
    BooleanPartialDecision.negative_value ArithmeticAssociatedStructure.inverses U.val b hc
  exact ⟨(K.map_comp U.val.arrow.hom (decision U hc)).symm.trans (congrArg K.map positive),
    (K.map_comp b.arrow.hom (decision U hc)).symm.trans (congrArg K.map negative)⟩

include i in
theorem no_total_extension (hPA : Entailment.Consistent 𝗣𝗔) (hc : (P).Consistent U.val) :
    ¬ RestrictionRetraction.HasTotalExtension ((constantData U i).val.map (decision U hc)) := by
  have h := (BooleanPartialDecision.inseparable_iff_noTotalExtension
    ArithmeticAssociatedStructure.inverses _ _ hc).mp (extension_inseparable U i hPA hc)
  exact fun he => h (((constantData U i).property.2.2 _).mp he)

theorem postcomposition :
    let j := Subobject.ofLE theory.val U.val i
    let F := ArithmeticAssociatedStructure.postcompose j
    j ≫ U.val.arrow = theory.val.arrow ∧ F.Full ∧ F.Faithful ∧ (¬ IsIso j → ¬ F.EssSurj) :=
  ⟨Subobject.ofLE_arrow i, ArithmeticAssociatedStructure.postcompose_full _,
    ArithmeticAssociatedStructure.postcompose_faithful _, ArithmeticAssociatedStructure.postcompose_not_essSurj _⟩

theorem split_turing_categories :
    Nonempty (CompatibleSplitSlices.TuringData (PartialMaps.Par (Over (theory.val : TotalSplit 𝗣𝗔)))) ∧
    Nonempty (CompatibleSplitSlices.TuringData (PartialMaps.Par (Over (U.val : TotalSplit 𝗣𝗔)))) :=
  ⟨⟨ArithmeticAssociatedStructure.turingData _⟩, ⟨ArithmeticAssociatedStructure.turingData _⟩⟩

local notation "B" => (U.val : TotalSplit 𝗣𝗔)

theorem full_subcategory :
    let J := CompatibleSplitSlices.inclusion (ρ := ArithmeticAssociatedStructure.actualRestriction)
      ArithmeticAssociatedStructure.restriction_eq ArithmeticAssociatedStructure.inverses B
    J.Full ∧ J.Faithful ∧ PreservesRestriction J :=
  ⟨CompatibleSplitSlices.inclusion_full _ _ _, CompatibleSplitSlices.inclusion_faithful _ _ _,
    CompatibleSplitSlices.inclusion_restriction _ _ _⟩

@[instance_reducible] def recursionCategory :=
  CompatibleSplitSlices.recursionCategory (ρ := ArithmeticAssociatedStructure.actualRestriction)
    ArithmeticAssociatedStructure.restriction_eq ArithmeticAssociatedStructure.inverses B
    (inferInstance : RecursionCategory.PRecursionCategory ArithmeticAssociatedStructure.Source)

def splittingEquivalence : SplitObject (ConstantSlice.Full.FullCategory (B).obj) ≌ PartialMaps.Par (Over B) :=
  CompatibleSplitSlices.splittingEquivalence (ρ := ArithmeticAssociatedStructure.actualRestriction)
    ArithmeticAssociatedStructure.restriction_eq ArithmeticAssociatedStructure.inverses B
    (RecursionCategory.PRecursionCategory.W (C := ArithmeticAssociatedStructure.Source))

theorem splitting_preserves_restriction :
    PreservesRestriction (splittingEquivalence U).functor ∧ PreservesRestriction (splittingEquivalence U).inverse :=
  ⟨CompatibleSplitSlices.splitting_restriction _ _ _ _, CompatibleSplitSlices.splitting_inverse_restriction _ _ _ _⟩

include i in
theorem original_faithful : (OriginalConstantFunctor.functor (B).obj).Faithful :=
  CompatibleSplitSlices.original_faithful (ρ := ArithmeticAssociatedStructure.actualRestriction)
    ArithmeticAssociatedStructure.restriction_eq ArithmeticAssociatedStructure.inverses B
    (extensionPoint U i) CategoryTheory.Limits.terminalIsTerminal

local instance : HasPullbacks (@RestrictionSubobjects.Tot Ambient inferInstance PCategory.inducedRestriction) :=
  CompatibleSplitSlices.pullbacks (ρ := ArithmeticAssociatedStructure.actualRestriction)
    ArithmeticAssociatedStructure.restriction_eq

local instance : RestrictionCategory Ambient := PCategory.inducedRestriction

theorem original_value {X Y : ArithmeticAssociatedStructure.Source} (f : X ⟶ Y) :
    (((OriginalConstantFunctor.functor (B).obj).map f).hom.hom).hom =
      PCategoryStruct.nearProd_map (B).obj.domain.hom f := rfl

open KleeneEquational.PrimeCoordinates in
/-- The image of the equational evaluator under the faithful functor from the
original recursion category, with the product comparison at its source. -/
theorem original_evaluator_isTuring :
    let F := OriginalConstantFunctor.functor (B).obj
    let N : ArithmeticAssociatedStructure.Source := omegaObject 𝗣𝗔
    @RecursionCategory.IsTuringMorphism (ConstantSlice.Full.FullCategory (B).obj) inferInstance
      (ConstantSlice.Full.productData (B).obj) (ConstantSlice.Full.productLaws (B).obj)
      (F.obj N) (F.obj N) (F.obj N)
      ((OriginalConstantFunctor.productComparison (B).obj N N).hom ≫ F.map SectionMorphism.evaluator) :=
  OriginalConstantFunctor.evaluator_isTuring (B).obj SectionMorphism.evaluator SectionMorphism.evaluator_isTuring

end CategoricalEssentialIncompleteness.V46.EquationalSignedTheory
