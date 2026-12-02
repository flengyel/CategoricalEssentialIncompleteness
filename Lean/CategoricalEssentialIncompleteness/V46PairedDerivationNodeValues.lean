/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationTreeMatching

/-! # The value of a paired constructor on an arbitrary matching input

The input pullback supplies the label and an ordered family of children in the
paired-code carrier. In every model the structure morphism forms the numerical
node from precisely these coordinates.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
open StandardInduction
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable {J : PredicateCategory T} {N : ℕ} (R : RulePresentation J N)

def inputRuleLabel (X : Over J) (i : Fin (N+1)) : R.ruleObject X i ⟶ R.instances i :=
  pullback.fst (R.premises i) (finitePowerMap X.hom i.val)

def inputChild (X : Over J) (i : Fin (N+1)) (k : Fin i.val) : R.ruleObject X i ⟶ X.left :=
  pullback.snd (R.premises i) (finitePowerMap X.hom i.val) ≫ finiteChild T X.left i.val k

@[reassoc] theorem ruleMap_child {X Y : Over J} (f : X ⟶ Y) (i : Fin (N+1)) (k : Fin i.val) :
    R.ruleMap f i ≫ inputChild T R Y i k = inputChild T R X i k ≫ f.left := by
  rw [inputChild,← Category.assoc,R.ruleMap_snd,Category.assoc,finiteChild_natural]
  simp only [inputChild,Category.assoc]

theorem treeConstructor_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (i : Fin (N+1)) (u : Obj T M (R.ruleObject (treeAlgebra T R).a i)) :
    ((F T M).map (treeConstructor T R i) u).val =
      node i.val ((F T M).map (inputRuleLabel T R (treeAlgebra T R).a i) u).val
        (fun k => ((F T M).map (inputChild T R (treeAlgebra T R).a i k) u).val) := by
  let e := overIso T R
  let r := (F T M).map (R.ruleMap e.inv i) u
  have hr : (F T M).map (R.ruleMap e.hom i) r = u := by
    change (F T M).map (R.ruleMap e.hom i) ((F T M).map (R.ruleMap e.inv i) u) = _
    rw [← Functor.map_comp_apply,← R.ruleMap_comp,Iso.inv_hom_id,R.ruleMap_id,Functor.map_id_apply]
  have hl : (F T M).map (inputLabel T R i) r = (F T M).map (inputRuleLabel T R (treeAlgebra T R).a i) u := by
    simpa only [inputRuleLabel,inputLabel,r,Functor.map_comp_apply,treeAlgebra] using congrArg (fun f => (F T M).map f u) (R.ruleMap_fst e.inv i)
  have ht := treeConstructor_node T R M i r
  rw [show (F T M).map (R.ruleMap (overIso T R).hom i) r = u from hr,hl] at ht
  apply ht.trans
  apply congrArg (node i.val _)
  funext k
  rw [← wordIso_value]
  change ((F T M).map e.hom.left ((F T M).map (inputChild _ _ _ i k) r)).val = _
  have hc := congrArg (fun f => (F T M).map f r) (ruleMap_child T R e.hom i k)
  simp only [Functor.map_comp_apply,hr] at hc
  simpa only [treeAlgebra,inputChild,Functor.map_comp_apply] using congrArg Subtype.val hc.symm

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
