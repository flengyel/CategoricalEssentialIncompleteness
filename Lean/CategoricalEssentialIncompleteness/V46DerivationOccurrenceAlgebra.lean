/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceComparison

/-! # The inference algebra on the occurrence certificates of Lemma 6.8

The graph of the root's witness search represents the conclusion morphism.
The comparison with postfix derivations commutes with that morphism and
with the structure morphism on ordered rule inputs. -/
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
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open TupleCoding StandardInduction
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] {F₀ : PredicateCategory T} {N : ℕ} (R : RulePresentation F₀ N)

def searchIndexOfTree := rootIndex R.instances (premiseIndex R) (labelIndex T R)

section Models
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* T] in
theorem searchIndex_eval (d z : M) :
    (eventualGraph (searchIndexOfTree T R)).val.Evalb ![d,z] ↔
      (printed T R).val.Evalb ![d] ∧ (output (labelIndex T R)).val.Evalb ![d,z] :=
  (SyntacticModel.uniform_model 𝗣𝗔 M (rootIndex_uniform R.instances (premiseIndex R) (labelIndex T R)) d z).trans
    (rootGraph_eval _ _ _ _ _)

theorem node_certificate (i : Fin (N+1)) (r : M) (x : Fin i.val → M) :
    (printed T R).val.Evalb ![node i.val r x] ↔
      (R.instances i).val.Evalb ![r] ∧ (∀ k,(printed T R).val.Evalb ![x k]) ∧
        ∃ z : Fin i.val → M,(eventualGraph (premiseIndex R i)).val.Evalb ![r,tuple .exponential .right i.val z] ∧
          ∀ k,(eventualGraph (searchIndexOfTree T R)).val.Evalb ![x k,z k] := by
  change (certificate N _).val.Evalb _ ↔ _
  rw [certificate_node _ (Nat.le_of_lt_succ i.isLt)]
  simp only [record_node,searchIndex_eval]
  constructor
  · rintro ⟨hx,_,hr,_,z,hp,hz⟩
    exact ⟨hr,hx,z,hp,fun k => ⟨hx k,hz k⟩⟩
  · rintro ⟨hr,hx,z,hp,hz⟩
    let a : Obj T M (R.instances i) := ⟨r,hr⟩
    exact ⟨hx,_,hr,(labelIndex_value T R M i a _).mpr rfl,z,hp,fun k => (hz k).2⟩

end Models

def rootConclusion : GraphMorphism T (printed T R) F₀ where
  graph := eventualGraph (searchIndexOfTree T R)
  support := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff,supportSentence_eval]
    intro d z h
    obtain ⟨hd,hz⟩ := (searchIndex_eval T R M _ _).mp h
    let p : Obj T M (carrier T R) := ⟨d,(certificate_carrier T R M d).mp hd⟩
    exact ⟨hd,((output_carrier T R M p z).mp hz).symm ▸ ((F T M).map (conclusion T R) p).property⟩
  total := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff,totalSentence_eval]
    intro d hd
    obtain ⟨z,hz⟩ := root_exists R.instances (premiseIndex R) (labelIndex T R) hd
    refine ⟨z,(searchIndex_eval T R M _ _).mpr ⟨hd,hz⟩,fun a ha => ?_⟩
    exact output_functional _ d a z ((searchIndex_eval T R M _ _).mp ha).2 hz

private theorem inclusion_value (C D : PredicateCategory T) (h : T ⊢ inclusionSentence C D)
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (p : Obj T M C) :
    ((F T M).map (representedArrow T (GraphMorphism.inclusion h)) p).val = p.val := by
  have he := (PredicateInterpretation.map_class_eq_iff T M (GraphMorphism.inclusion h) p _).mp rfl
  exact ((GraphMorphism.identityGraph_eval C _ _).mp he).2

theorem carrierIso_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (p : Obj T M (printed T R)) :
    ((F T M).map (carrierIso T R).hom p).val = p.val := inclusion_value T _ _ _ M p

theorem conclusion_square :
    (carrierIso T R).hom ≫ conclusion T R = representedArrow T (rootConclusion T R) := by
  apply PredicateInterpretation.jointly_faithful T
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
  apply ConcreteCategory.hom_ext
  intro p
  rw [Functor.map_comp_apply]
  change (F T M).map (conclusion T R) ((F T M).map (carrierIso T R).hom p) = _
  let q := (F T M).map (carrierIso T R).hom p
  let z := (F T M).map (representedArrow T (rootConclusion T R)) p
  have hz := (PredicateInterpretation.map_class_eq_iff T M (rootConclusion T R) p z).mp rfl
  have h := ((searchIndex_eval T R M p.val z.val).mp hz).2
  rw [← carrierIso_value T R M p] at h
  exact Subtype.ext ((output_carrier T R M q z.val).mp h).symm

def certificateOverIso : Over.mk (representedArrow T (rootConclusion T R)) ≅ (treeAlgebra T R).a :=
  Over.isoMk (carrierIso T R) (conclusion_square T R)

def certificateAlgebra : Endofunctor.Algebra R.inference where
  a := Over.mk (representedArrow T (rootConclusion T R))
  str := R.inference.map (certificateOverIso T R).hom ≫ (treeAlgebra T R).str ≫ (certificateOverIso T R).inv

def certificateAlgebraIso : certificateAlgebra T R ≅ derivationAlgebra T R :=
  (Endofunctor.Algebra.isoMk (certificateOverIso T R) (by simp [certificateAlgebra])) ≪≫ (algebraIso T R).symm

def certificateInitial : IsInitial (certificateAlgebra T R) :=
  (derivationInitial T R).ofIso (certificateAlgebraIso T R).symm

theorem certificate_fold (B : Endofunctor.Algebra R.inference) :
    (certificateAlgebra T R).str ≫ ((certificateInitial T R).to B).f =
      R.inference.map ((certificateInitial T R).to B).f ≫ B.str := ((certificateInitial T R).to B).h.symm

def certificateConstructor (i : Fin (N+1)) :
    R.ruleObject (certificateAlgebra T R).a i ⟶ (certificateAlgebra T R).a.left :=
  Sigma.ι (R.ruleObject (certificateAlgebra T R).a) i ≫ (certificateAlgebra T R).str.left

theorem certificateConstructor_conclusion (i : Fin (N+1)) :
    certificateConstructor T R i ≫ representedArrow T (rootConclusion T R) =
      R.ruleConclusion (certificateAlgebra T R).a i := by
  unfold certificateConstructor
  change (Sigma.ι _ i ≫ (certificateAlgebra T R).str.left) ≫ (certificateAlgebra T R).a.hom = _
  rw [Category.assoc,Over.w (certificateAlgebra T R).str]
  exact Sigma.ι_comp_desc _ i

theorem certificateConstructor_transport (i : Fin (N+1)) :
    R.ruleMap (certificateAlgebraIso T R).inv.f i ≫ certificateConstructor T R i =
      derivationConstructor T R i ≫ (certificateAlgebraIso T R).inv.f.left := by
  have h := (certificateAlgebraIso T R).inv.h
  have he := congrArg (fun f => Sigma.ι (R.ruleObject (derivationAlgebra T R).a) i ≫ f.left) h
  change Sigma.ι _ i ≫ Limits.Sigma.map _ ≫ (certificateAlgebra T R).str.left =
    Sigma.ι _ i ≫ (derivationAlgebra T R).str.left ≫ (certificateAlgebraIso T R).inv.f.left at he
  simpa only [derivationConstructor,certificateConstructor,Category.assoc,Sigma.ι_map_assoc] using he

theorem certificateConstructor_node (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (i : Fin (N+1)) (s : Obj T M (R.ruleObject (derivationAlgebra T R).a i)) :
    ((F T M).map (certificateConstructor T R i)
      ((F T M).map (R.ruleMap (certificateAlgebraIso T R).inv.f i) s)).val =
      node i.val ((F T M).map (inputLabel T R i) s).val
        (fun k => ((F T M).map (encode T R) ((F T M).map (typedChild T R i k) s)).val) := by
  have hn := congrArg (fun f => (F T M).map f s) (certificateConstructor_transport T R i)
  simp only [Functor.map_comp_apply] at hn
  rw [hn]
  let d := (F T M).map (derivationConstructor T R i) s
  let q := (F T M).map (wordIso T R).hom d
  have hi := congrArg (fun f => (F T M).map f q) (carrierIso T R).inv_hom_id
  simp only [Functor.map_comp_apply,Functor.map_id_apply] at hi
  change ((F T M).map ((wordIso T R).hom ≫ (carrierIso T R).inv) d).val = _
  rw [Functor.map_comp_apply]
  exact (carrierIso_value T R M ((F T M).map (carrierIso T R).inv q)).symm.trans
    ((congrArg Subtype.val hi).trans ((wordIso_value T R M d).trans (encode_node T R M i s)))

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
