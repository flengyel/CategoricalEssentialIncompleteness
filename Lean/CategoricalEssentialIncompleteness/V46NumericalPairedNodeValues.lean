/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46NumericalPairedDerivations
public import CategoricalEssentialIncompleteness.V46PairedDerivationNodeValues

/-! # Values of numerical inference constructors in paired coordinates

At an input of a numerical rule, pass to the standard predicate coordinates for
the label and children. The constructor forms the arity-tagged node from these
coordinates. The label coordinate is the numerical code of its tuple.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.NumericalDerivation.PairedCodes
open SyntacticDerivation SyntacticLists
local notation "E" => NumericalNamed.literalEquivalence

def presentation {X : NumericalTuples.Object} {A : PredicateCategory 𝗧𝗔}
    (e : (E).inverse.obj X ≅ A) : X ≅ NumericalCoordinates.predicateObject A :=
  ((E).counitIso.app X).symm ≪≫ (E).functor.mapIso e ≪≫ NumericalCoordinates.predicatePresentationIso A

private theorem presentation_square {X Y : NumericalTuples.Object} {A B : PredicateCategory 𝗧𝗔}
    (e : (E).inverse.obj X ≅ A) (e' : (E).inverse.obj Y ≅ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : e.hom ≫ g = (E).inverse.map f ≫ e'.hom) :
    (presentation e).hom ≫ NumericalCoordinates.predicateMap g = f ≫ (presentation e').hom := by
  simp only [presentation,NumericalCoordinates.predicateMap,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
    Category.assoc,Iso.hom_inv_id_assoc]
  change (E).counitIso.inv.app X ≫ (E).functor.map e.hom ≫ (E).functor.map g ≫ _ = _
  rw [← Functor.map_comp_assoc,h,Functor.map_comp,Category.assoc]
  exact (E).counitIso.inv.naturality_assoc f _ |>.symm

private theorem cancelPresentation {X Y Z : NumericalTuples.Object} (u : X ⟶ Y) (e : Z ≅ Y) :
    (u ≫ e.inv) ≫ 𝟙 Z ≫ e.hom = u := by simp

private theorem labelPresentation (X : NumericalTuples.Object) :
    (presentation (X := X) (Iso.refl _)).hom = (NumericalCoordinates.codedObjectIso X).inv := by
  let A := (E).inverse.obj X
  change ((NumericalCoordinates.codedObjectIso X).inv ≫ (NumericalCoordinates.predicatePresentationIso A).inv) ≫
    (E).functor.map (𝟙 A) ≫ (NumericalCoordinates.predicatePresentationIso A).hom = _
  rw [(E).functor.map_id A]
  exact cancelPresentation (NumericalCoordinates.codedObjectIso X).inv (NumericalCoordinates.predicatePresentationIso A)

variable {J : NumericalTuples.Object} {N : ℕ} (R : RulePresentation J N)

def codeConstructor (i : Fin (N+1)) : R.ruleObject (codeAlgebra R).a i ⟶ codeObject R :=
  Sigma.ι _ i ≫ (codeAlgebra R).str.left

def rawInputs (i : Fin (N+1)) : (E).inverse.obj (R.ruleObject (codeAlgebra R).a i) ≅
    (rules R).ruleObject (RecursiveCodes.treeAlgebra 𝗧𝗔 (rules R)).a i :=
  FiniteRuleTransport.ruleObjectIso (E).inverse R (codeAlgebra R).a i ≪≫
    { hom := (rules R).ruleMap (algebraIso R).hom.f i
      inv := (rules R).ruleMap (algebraIso R).inv.f i
      hom_inv_id := by
        rw [← RulePresentation.ruleMap_comp,show (algebraIso R).hom.f ≫ (algebraIso R).inv.f = 𝟙 _ from
          ((Endofunctor.Algebra.forget _).mapIso (algebraIso R)).hom_inv_id]
        exact (rules R).ruleMap_id _ _
      inv_hom_id := by
        rw [← RulePresentation.ruleMap_comp,show (algebraIso R).inv.f ≫ (algebraIso R).hom.f = 𝟙 _ from
          ((Endofunctor.Algebra.forget _).mapIso (algebraIso R)).inv_hom_id]
        exact (rules R).ruleMap_id _ _ }

def inputCoordinates (i : Fin (N+1)) : R.ruleObject (codeAlgebra R).a i ≅
    NumericalCoordinates.predicateObject ((rules R).ruleObject (RecursiveCodes.treeAlgebra 𝗧𝗔 (rules R)).a i) :=
  presentation (rawInputs R i)

private theorem rawInputs_constructor (i : Fin (N+1)) :
    (rawInputs R i).hom ≫ RecursiveCodes.treeConstructor 𝗧𝗔 (rules R) i =
      (E).inverse.map (codeConstructor R i) ≫ (predicateIso R).hom := by
  let A := mapped R
  let B := RecursiveCodes.treeAlgebra 𝗧𝗔 (rules R)
  have h := congrArg (fun f => Sigma.ι ((rules R).ruleObject A.a) i ≫ f.left) (algebraIso R).hom.h
  change Sigma.ι _ i ≫ Limits.Sigma.map _ ≫ B.str.left = Sigma.ι _ i ≫ A.str.left ≫ (predicateIso R).hom at h
  rw [Sigma.ι_map_assoc] at h
  change (_ ≫ (rules R).ruleMap (algebraIso R).hom.f i) ≫ (Sigma.ι _ i ≫ B.str.left) = _
  rw [Category.assoc,h]
  rw [show A.str.left = _ from FiniteInferenceEvaluation.algebra_str (E).inverse R (codeAlgebra R)]
  rw [Category.assoc (FiniteInferenceEvaluation.sumIso (E).inverse R (codeAlgebra R).a).inv]
  have hi := FiniteInferenceEvaluation.sumIso_iota (E).inverse R (codeAlgebra R).a i
  rw [← Category.assoc]
  apply (congrArg (fun f => f ≫ (FiniteInferenceEvaluation.sumIso (E).inverse R (codeAlgebra R).a).inv ≫
    (E).inverse.map (codeAlgebra R).str.left ≫ (predicateIso R).hom) hi.symm).trans
  rw [Category.assoc,Iso.hom_inv_id_assoc]
  simp only [codeConstructor,Functor.map_comp,Category.assoc]

theorem constructor_value (i : Fin (N+1)) (u : NumericalTuples.Point (R.ruleObject (codeAlgebra R).a i)) :
    ((iso R).hom.toFun ((codeConstructor R i).toFun u)).val =
      RecursiveCodes.node i.val
        ((F 𝗧𝗔 ℕ).map (RecursiveCodes.inputRuleLabel 𝗧𝗔 (rules R) _ i) ((inputCoordinates R i).hom.toFun u)).val
        (fun k => ((F 𝗧𝗔 ℕ).map (RecursiveCodes.inputChild 𝗧𝗔 (rules R) _ i k)
          ((inputCoordinates R i).hom.toFun u)).val) := by
  have h := congrArg (fun f => f.toFun u)
    (presentation_square (rawInputs R i) (predicateIso R) (codeConstructor R i)
      (RecursiveCodes.treeConstructor 𝗧𝗔 (rules R) i) (rawInputs_constructor R i))
  have hc := RecursiveCodes.treeConstructor_value 𝗧𝗔 (rules R) ℕ i ((inputCoordinates R i).hom.toFun u)
  exact (congrArg Subtype.val h.symm).trans
    ((NumericalCoordinates.predicateMap_val (RecursiveCodes.treeConstructor 𝗧𝗔 (rules R) i)
      ((inputCoordinates R i).hom.toFun u)).trans hc)

theorem input_label_value (i : Fin (N+1)) (u : NumericalTuples.Point (R.ruleObject (codeAlgebra R).a i)) :
    ((F 𝗧𝗔 ℕ).map (RecursiveCodes.inputRuleLabel 𝗧𝗔 (rules R) _ i) ((inputCoordinates R i).hom.toFun u)).val =
      NumericalTuples.code (R.instances i).dimension ((pullback.fst (R.premises i)
        (finitePowerMap (codeAlgebra R).a.hom i.val)).toFun u).val := by
  let f := pullback.fst (R.premises i) (finitePowerMap (codeAlgebra R).a.hom i.val)
  let g := RecursiveCodes.inputRuleLabel 𝗧𝗔 (rules R) (RecursiveCodes.treeAlgebra 𝗧𝗔 (rules R)).a i
  have h : (rawInputs R i).hom ≫ g = (E).inverse.map f ≫ (Iso.refl _).hom := by
    change (_ ≫ (rules R).ruleMap (algebraIso R).hom.f i) ≫ pullback.fst _ _ = _
    rw [Category.assoc,RulePresentation.ruleMap_fst]
    exact (FiniteRuleTransport.ruleObjectIso_fst (E).inverse R (codeAlgebra R).a i).trans
      (Category.comp_id ((E).inverse.map f)).symm
  have w := congrArg (fun q => q.toFun u) (presentation_square (rawInputs R i) (Iso.refl _) f g h)
  rw [labelPresentation] at w
  exact (NumericalCoordinates.predicateMap_val g ((inputCoordinates R i).hom.toFun u)).symm.trans
    (congrArg Subtype.val w)

end CategoricalEssentialIncompleteness.V46.NumericalDerivation.PairedCodes
