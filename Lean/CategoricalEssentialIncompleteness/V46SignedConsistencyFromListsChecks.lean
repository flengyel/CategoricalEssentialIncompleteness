module

public import CategoricalEssentialIncompleteness.V46SignedConsistencyFromLists
public import CategoricalEssentialIncompleteness.V46WeakChoiceTotalMonomorphisms

/-! # Corollary 4.8 and Proposition 4.9 at the hypotheses of Theorem 4.7 -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46
open FiniteSupportConsistency

example {C : Type u} [Category.{v} C] [RestrictionCategory C] [Splits C] [WeakChoice C] :
    RestrictionSubobjects.MonoInverses C :=
  RestrictionSubobjects.monoInversesOfWeakChoice

section Total
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (A : D) → StableListAlgebra A) {V X W : D}
variable (F : NullaryPresentations V) (a b : Subobject X) (dX : DecidableVariables X)

example : SyntaxPolynomial.formulaExpression V (fun n => if n = 0 then X else ⊥_ D) 0 =
    SyntaxPolynomial.formulaExpression V (fun _ => X) 0 := rfl

example : SupportSound F a b (lists X) dX (lists (a : D)) :=
  SignedFirstOrder.supportSoundFromLists lists F a b (lists X) dX (lists (a : D))

example (hd : a ⊓ b = ⊥)
    (d e : W ⟶ (F.proofs X (SignedFirstOrder.axioms F a b)).a.left) :
    let c := (F.proofs X (SignedFirstOrder.axioms F a b)).a.hom
    let A := lists (a : D)
    let k := prod.lift (d ≫ positiveLabels F a b A) (e ≫ positiveLabels F a b A) ≫
      A.append ≫ mapLabels A (lists X) a.arrow
    let eval := ParameterizedBooleanValuation.evaluate (F.syntaxData X) (lists X).algebra.carrier
      (atomAssignment (lists X) dX)
    eval k (d ≫ c) = Two.constant W true ∧ eval k (e ≫ c) = Two.constant W true :=
  SignedSupportSoundness.common_truth F a b (lists X) dX (lists (a : D)) (lists (b : D))
    (SignedFirstOrder.initialOverLists lists F a b (lists X)) hd d e

variable (dV : DecidableVariables V)
local notation "Free" => TwoSortedSyntaxRules.nullaryFromLists lists V dV

example (hd : a ⊓ b = ⊥) (hc : ((Free).presentation X).Consistent (SignedFirstOrder.theory Free a b).val) :
    ((Free).presentation X).EssentiallyIncomplete (SignedFirstOrder.theory Free a b) ↔
      ¬ ∃ p n : Subobject X, IsCompl p n ∧ a ≤ p ∧ b ≤ n :=
  SignedFirstOrder.essential_incomplete_iff_no_subobject_separator lists V dV a b hd hc

end Total

section Restriction
open RestrictionSubobjects
variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Splits C]
variable [Regular (Tot C)] [FinitaryExtensive (Tot C)] (m : MonoInverses C)
variable (lists : (A : Tot C) → StableListAlgebra A) (V : Tot C) (dV : DecidableVariables V)
variable {X : Tot C} (a b : Subobject X) (hd : a ⊓ b = ⊥)
local notation "Free" => TwoSortedSyntaxRules.nullaryFromLists lists V dV
local notation "U" => SignedFirstOrder.theory Free a b
local notation "Insep" => @Inseparable C _ _ (zerosOfMonoInverses m)
  (restrictionZeroOfMonoInverses m) (domainJoins m) X.obj

example (hc : ((Free).presentation X).Consistent (U).val) :
    ((Free).presentation X).EssentiallyIncomplete U ↔ Insep (domain m a) (domain m b) :=
  SignedFirstOrder.essential_incomplete_iff_inseparable_from_lists m lists V dV a b hd hc

example (dX : DecidableVariables X) :
    ((Free).presentation X).Consistent (U).val ∧
      (((Free).presentation X).EssentiallyIncomplete U ↔ Insep (domain m a) (domain m b)) :=
  SignedFirstOrder.consistent_and_essential_incomplete_iff_inseparable m lists V dV dX a b hd

end Restriction

#print axioms RestrictionSubobjects.partialMonoOfTotalMono
#print axioms RestrictionSubobjects.monoInversesOfWeakChoice
#print axioms SignedFirstOrder.theory_isGLB
#print axioms SignedFirstOrder.initialOverLists
#print axioms SignedFirstOrder.supportSoundFromLists
#print axioms SignedFirstOrder.essential_incomplete_iff_no_subobject_separator
#print axioms SignedFirstOrder.essential_incomplete_iff_inseparable_from_lists
#print axioms SignedFirstOrder.consistent_and_essential_incomplete_iff
#print axioms SignedFirstOrder.consistent_and_essential_incomplete_iff_inseparable

end CategoricalEssentialIncompleteness.V46
