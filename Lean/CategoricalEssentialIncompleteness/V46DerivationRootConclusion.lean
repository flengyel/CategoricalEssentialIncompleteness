/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationTreeMatching

/-! # The conclusion of a paired node

A point of the recursive carrier decodes to the original rule label. Its
conclusion is the value of that rule's conclusion morphism at the label. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists
open CategoricalEssentialIncompleteness.LocalConnectedness
open FailureOfComposition.ConcreteEvaluator
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
open StandardInduction
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] {F₀ : PredicateCategory T} {N : ℕ} (R : RulePresentation F₀ N)
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def labelIndex (i : Fin (N+1)) : ℕ := SyntacticSearch.searchIndex (chosenGraph T (R.conclusion i)).graph

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem labelIndex_value (i : Fin (N+1)) (r : Obj T M (R.instances i)) (z : M) :
    (eventualGraph (labelIndex T R i)).val.Evalb ![r.val,z] ↔ z = ((F T M).map (R.conclusion i) r).val := by
  let f := chosenGraph T (R.conclusion i)
  have hv := (chosenGraph_map_iff T M (R.conclusion i) r _).mpr rfl
  change (eventualGraph (SyntacticSearch.searchIndex f.graph)).val.Evalb ![r.val,z] ↔ _
  rw [SyntacticModel.uniform_model T M (SyntacticSearch.search_uniform_of_functional T f.graph f.functional)]
  exact ⟨fun h => (f.total_model M r.val r.property).unique h hv,fun h => h ▸ hv⟩

theorem root_cases (p : Obj T M (carrier T R)) :
    ∃ (i : Fin (N+1)) (r : Obj T M (R.instances i)) (x : Fin i.val → M),
      p.val = node i.val r.val x ∧ (F T M).map (conclusion T R) p = (F T M).map (R.conclusion i) r := by
  obtain ⟨w,hw⟩ := (carrier_eval T R M p.val).mp p.property
  obtain ⟨i,s,rfl⟩ := derivation_constructor_cases T M R w
  let r := (F T M).map (inputLabel T R i) s
  refine ⟨i,r,_,hw.symm.trans (encode_node T R M i s),?_⟩
  let w := (F T M).map (derivationConstructor T R i) s
  have hp : (F T M).map (wordIso T R).hom w = p :=
    Subtype.ext ((wordIso_value T R M w).trans hw)
  rw [← hp,← Functor.map_comp_apply,wordIso_conclusion]
  change (F T M).map (derivationAlgebra T R).a.hom ((F T M).map (derivationConstructor T R i) s) = _
  rw [← Functor.map_comp_apply,derivationConstructor_conclusion]
  exact (F T M).map_comp_apply (inputLabel T R i) (R.conclusion i) s

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
