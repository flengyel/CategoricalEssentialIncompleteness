/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationTreeComparison

/-! # Valid paired nodes and their conclusion and fold equations

A numerical node lies in the recursive carrier exactly when its label and ordered
children form an input of the corresponding inference summand. -/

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
variable {F₀ : PredicateCategory T} {N : ℕ} (R : RulePresentation F₀ N)

section Models
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T]

theorem carrier_eval (z : M) :
    (carrier T R).val.Evalb ![z] ↔
      ∃ d : Obj T M (derivationAlgebra T R).a.left, ((F T M).map (encode T R) d).val = z := by
  let g := chosenGraph T (encode T R)
  change (imageCarrier g.graph).val.Evalb ![z] ↔ _
  rw [imageCarrier_eval]
  constructor
  · rintro ⟨w,hw⟩
    let d : Obj T M (derivationAlgebra T R).a.left := ⟨w,(g.support_model M w z hw).1⟩
    let v : Obj T M numbers := ⟨z,(g.support_model M w z hw).2⟩
    exact ⟨d,congrArg Subtype.val ((chosenGraph_map_iff T M (encode T R) d v).mp hw)⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d.val,(chosenGraph_map_iff T M _ d _).mpr rfl⟩

theorem wordIso_value (d : Obj T M (derivationAlgebra T R).a.left) :
    ((F T M).map (wordIso T R).hom d).val = ((F T M).map (encode T R) d).val := by
  let g := chosenGraph T (encode T R)
  let y := (F T M).map (representedArrow T g.corestriction) d
  change y.val = _
  have h := (PredicateInterpretation.map_class_eq_iff T M g.corestriction d y).mp rfl
  let v : Obj T M numbers := ⟨y.val,(g.support_model M _ _ h).2⟩
  exact (congrArg Subtype.val ((chosenGraph_map_iff T M (encode T R) d v).mp h)).symm

theorem wordIso_conclusion :
    (wordIso T R).hom ≫ conclusion T R = (derivationAlgebra T R).a.hom := by
  simp [conclusion]

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem carrier_node (i : Fin (N+1)) (a : M) (d : Fin i.val → M) :
    (carrier T R).val.Evalb ![node i.val a d] ↔
      ∃ r : Obj T M (R.ruleObject (derivationAlgebra T R).a i),
        ((F T M).map (inputLabel T R i) r).val = a ∧
          ∀ k, ((F T M).map (encode T R) ((F T M).map (typedChild T R i k) r)).val = d k := by
  rw [carrier_eval]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨j,r,rfl⟩ := derivation_constructor_cases T M R w
    rw [encode_node] at hw
    have hj : j = i := Fin.ext (node_arity hw)
    subst j
    obtain ⟨hl,hc⟩ := node_injective hw
    exact ⟨r,hl,congrFun hc⟩
  · rintro ⟨r,hr,hc⟩
    refine ⟨(F T M).map (derivationConstructor T R i) r,?_⟩
    rw [encode_node,hr]
    exact congrArg (node i.val a) (funext hc)

theorem zero_invalid : ¬ (carrier T R).val.Evalb (M := M) ![0] := by
  intro h
  obtain ⟨w,hw⟩ := (carrier_eval T R M 0).mp h
  obtain ⟨i,r,rfl⟩ := derivation_constructor_cases T M R w
  rw [encode_node] at hw
  exact (ne_of_gt (by simp [node])) hw

end Models

/-- The structure morphism restricted to one summand at the recursive codes. -/
def treeConstructor (i : Fin (N+1)) :
    R.ruleObject (treeAlgebra T R).a i ⟶ (treeAlgebra T R).a.left :=
  Sigma.ι (R.ruleObject (treeAlgebra T R).a) i ≫ (treeAlgebra T R).str.left

@[reassoc] theorem treeConstructor_conclusion (i : Fin (N+1)) :
    treeConstructor T R i ≫ conclusion T R = R.ruleConclusion (treeAlgebra T R).a i := by
  unfold treeConstructor
  change (Sigma.ι _ i ≫ (treeAlgebra T R).str.left) ≫ (treeAlgebra T R).a.hom = _
  rw [Category.assoc, Over.w (treeAlgebra T R).str]
  exact Sigma.ι_comp_desc _ i

theorem wordIso_constructor (i : Fin (N+1)) :
    R.ruleMap (overIso T R).hom i ≫ treeConstructor T R i =
      derivationConstructor T R i ≫ (wordIso T R).hom := by
  have h := (algebraIso T R).hom.h
  have he := congrArg (fun f => Sigma.ι (R.ruleObject (derivationAlgebra T R).a) i ≫ f.left) h
  change Sigma.ι _ i ≫ Limits.Sigma.map _ ≫ (treeAlgebra T R).str.left =
    Sigma.ι _ i ≫ (derivationAlgebra T R).str.left ≫ (wordIso T R).hom at he
  have hmap : (algebraIso T R).hom.f = (overIso T R).hom := rfl
  simpa only [derivationConstructor, treeConstructor, Category.assoc, Sigma.ι_map_assoc, hmap] using he

theorem treeConstructor_node (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (i : Fin (N+1)) (r : Obj T M (R.ruleObject (derivationAlgebra T R).a i)) :
    ((F T M).map (treeConstructor T R i) ((F T M).map (R.ruleMap (overIso T R).hom i) r)).val =
      node i.val ((F T M).map (inputLabel T R i) r).val
        (fun k => ((F T M).map (encode T R) ((F T M).map (typedChild T R i k) r)).val) := by
  have he := congrArg (fun f => (F T M).map f r) (wordIso_constructor T R i)
  simp only [Functor.map_comp_apply] at he
  exact (congrArg Subtype.val he).trans ((wordIso_value T R M _).trans (encode_node T R M i r))

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
