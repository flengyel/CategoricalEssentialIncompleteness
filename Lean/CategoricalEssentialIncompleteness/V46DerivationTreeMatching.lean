/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationTreeConstructors
public import CategoricalEssentialIncompleteness.V46DerivationConclusionInduction

/-! # The premise and conclusion tests for a recursive derivation node -/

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
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem matching_children (i : Fin (N+1)) (r : Obj T M (R.instances i))
    (p : Fin i.val → Obj T M (derivationAlgebra T R).a.left)
    (h : ∀ k, (F T M).map (R.premises i ≫ finiteChild T F₀ i.val k) r =
      (F T M).map (derivationAlgebra T R).a.hom (p k)) :
    ∃ s : Obj T M (R.ruleObject (derivationAlgebra T R).a i),
      (F T M).map (inputLabel T R i) s = r ∧ ∀ k, (F T M).map (typedChild T R i k) s = p k := by
  obtain ⟨a,ha⟩ := SyntacticFiniteDerivations.powerPoints_exists T M _ i.val p
  let c := (derivationAlgebra T R).a.hom
  have hm : (F T M).map (R.premises i) r = (F T M).map (finitePowerMap c i.val) a := by
    apply SyntacticFiniteDerivations.powerPoints_ext T M _ i.val
    intro k
    have hn := congrArg (fun f => (F T M).map f a) (finiteChild_natural T c i.val k)
    simp only [Functor.map_comp_apply] at hn
    exact ((F T M).map_comp_apply _ _ r).symm.trans
      ((h k).trans ((congrArg ((F T M).map c) (ha k).symm).trans hn.symm))
  obtain ⟨s,hs,ht⟩ := Types.exists_of_isPullback
    ((IsPullback.of_hasPullback (R.premises i) (finitePowerMap c i.val)).map (F T M)) r a hm
  refine ⟨s,hs,fun k => ?_⟩
  change (F T M).map (pullback.snd (R.premises i) (finitePowerMap c i.val) ≫ finiteChild T _ i.val k) s = p k
  rw [Functor.map_comp_apply,ht,ha]

/-- Each encoded child satisfies the recursive carrier predicate and has the
conclusion prescribed for its position by the original rule instance. -/
theorem node_domain (i : Fin (N+1)) (a : M) (d : Fin i.val → M) :
    (carrier T R).val.Evalb ![node i.val a d] ↔
      ∃ r : Obj T M (R.instances i), r.val = a ∧
      ∃ p : Fin i.val → Obj T M (carrier T R), (∀ k, (p k).val = d k) ∧
        ∀ k, (F T M).map (R.premises i ≫ finiteChild T F₀ i.val k) r =
          (F T M).map (conclusion T R) (p k) := by
  rw [carrier_node]
  constructor
  · rintro ⟨s,hs,hp⟩
    let r := (F T M).map (inputLabel T R i) s
    let q (k : Fin i.val) := (F T M).map (typedChild T R i k) s
    refine ⟨r,hs,fun k => (F T M).map (wordIso T R).hom (q k),
      fun k => (wordIso_value T R M (q k)).trans (hp k),fun k => ?_⟩
    have h := congrArg (fun f => (F T M).map f s) (typedChild_conclusion T R i k)
    change (F T M).map _ s = (F T M).map (inputLabel T R i ≫ R.premises i ≫ finiteChild T F₀ i.val k) s at h
    simp only [Functor.map_comp_apply] at h
    have hc := congrArg (fun f => (F T M).map f (q k)) (wordIso_conclusion T R)
    simp only [Functor.map_comp_apply] at hc
    rw [Functor.map_comp_apply]
    exact h.symm.trans hc.symm
  · rintro ⟨r,hr,p,hp,hm⟩
    let q (k : Fin i.val) := (F T M).map (wordIso T R).inv (p k)
    have hh := fun k => (hm k).trans ((F T M).map_comp_apply _ _ (p k))
    obtain ⟨s,hs,hs'⟩ := matching_children T R M i r q hh
    refine ⟨s,(congrArg Subtype.val hs).trans hr,fun k => ?_⟩
    rw [hs' k,← wordIso_value]
    have hi := congrArg (fun f => (F T M).map f (p k)) (wordIso T R).inv_hom_id
    simp only [Functor.map_comp_apply,Functor.map_id_apply] at hi
    exact (congrArg Subtype.val hi).trans (hp k)

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
