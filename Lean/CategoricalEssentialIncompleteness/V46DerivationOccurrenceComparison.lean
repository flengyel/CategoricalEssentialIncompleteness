/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceSearch
public import CategoricalEssentialIncompleteness.V46DerivationPremiseCoordinates
public import CategoricalEssentialIncompleteness.V46DerivationRootConclusion

/-! # Occurrence certificates and the typed postfix carrier

The right-tuple premise program supplies the ordered projections of the
original rule. Induction on an internal node number identifies the explicit
certificate with the image of the postfix algebra's numerical fold. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists
open FailureOfComposition.ConcreteEvaluator
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open StandardInduction TupleCoding
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] {F₀ : PredicateCategory T} {N : ℕ} (R : RulePresentation F₀ N)

def printed : 𝚺₁.Semisentence 1 := treePredicate R.instances (premiseIndex R) (labelIndex T R)

section Models
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem output_carrier (p : Obj T M (carrier T R)) (z : M) :
    (output (labelIndex T R)).val.Evalb ![p.val,z] ↔ z = ((F T M).map (conclusion T R) p).val := by
  obtain ⟨i,r,x,hp,hc⟩ := root_cases T R M p
  rw [hp,output_node,labelIndex_value,hc]

private theorem node_comparison (i : Fin (N+1)) (a : M) (x : Fin i.val → M)
    (ih : ∀ k,(printed T R).val.Evalb ![x k] ↔ (carrier T R).val.Evalb ![x k]) :
    (printed T R).val.Evalb ![node i.val a x] ↔ (carrier T R).val.Evalb ![node i.val a x] := by
  rw [printed,treePredicate,certificate_node _ (Nat.le_of_lt_succ i.isLt),node_domain]
  simp only [record_node]
  constructor
  · rintro ⟨hc,z,hr,hz,ys,hy,ht⟩
    let r : Obj T M (R.instances i) := ⟨a,hr⟩
    let p (k : Fin i.val) : Obj T M (carrier T R) := ⟨x k,(ih k).mp (hc k)⟩
    refine ⟨r,rfl,p,fun _ => rfl,fun k => Subtype.ext ?_⟩
    exact (((premiseIndex_value T M R i r ys).mp hy) k).symm.trans
      ((output_carrier T R M (p k) _).mp (ht k))
  · rintro ⟨r,rfl,p,hp,hm⟩
    let ys (k : Fin i.val) := ((F T M).map (conclusion T R) (p k)).val
    refine ⟨fun k => (ih k).mpr (hp k ▸ (p k).property),_,r.property,
      (labelIndex_value T R M i r _).mpr rfl,ys,(premiseIndex_value T M R i r ys).mpr ?_,?_⟩
    · exact fun k => congrArg Subtype.val (hm k).symm
    · intro k
      rw [← hp k]
      exact (output_carrier T R M (p k) _).mpr rfl

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem iff_defined (A B : 𝚺₁.Semisentence 1) :
    𝚷-[2].DefinablePred (fun d : M => A.val.Evalb ![d] ↔ B.val.Evalb ![d]) := by
  let a : 𝚺₁.Semiformula M 1 := A.rew Rew.emb
  let b : 𝚺₁.Semiformula M 1 := B.rew Rew.emb
  refine ⟨.mkPi (a.val 🡘 b.val) (Hierarchy.iff_iff.mpr
    ⟨a.sigma_prop.strict_mono _ (by decide),a.sigma_prop.strict_mono _ (by decide),
      b.sigma_prop.strict_mono _ (by decide),b.sigma_prop.strict_mono _ (by decide)⟩),?_⟩
  intro e
  simp [a,b,← Matrix.fun_eq_vec_one e]

theorem certificate_carrier (d : M) : (printed T R).val.Evalb ![d] ↔ (carrier T R).val.Evalb ![d] := by
  apply InductionOnHierarchy.order_induction_sigma 𝚷 2 (iff_defined M _ _) _ d
  intro d ih
  by_cases h : ∃ (i : Fin (N+1)) (a : M) (x : Fin i.val → M),d=node i.val a x
  · obtain ⟨i,a,x,rfl⟩ := h
    exact node_comparison T R M i a x (fun k => ih _ (child_lt_node i.val a x k))
  · constructor
    · intro hc
      exact False.elim (h (occurrence_cases N ((certificate_eval _ _ _).mp hc).1))
    · intro hc
      obtain ⟨i,r,x,hd,_⟩ := root_cases T R M ⟨d,hc⟩
      exact False.elim (h ⟨i,r.val,x,hd⟩)

end Models

theorem certificate_carrier_T :
    T ⊢ “∀ d, !(printed T R).val d ↔ !(carrier T R).val d” := by
  apply complete.{0} T
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
  simpa [models_iff] using certificate_carrier T R M

/-- The comparison keeps the actual paired number at every point. -/
def carrierIso : CategoryTheory.Iso (C := PredicateCategory T) (printed T R) (carrier T R) := by
  let f := @GraphMorphism.inclusion T _ (printed T R) (carrier T R) (by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff,inclusionSentence_eval]
    exact fun d => (certificate_carrier T R M d).mp)
  apply PredicateInterpretation.isoOfModelsBijective T f
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
  have he (p : Obj T M (printed T R)) : ((F T M).map (representedArrow T f) p).val=p.val := by
    have h := (PredicateInterpretation.map_class_eq_iff T M f p _).mp rfl
    exact ((GraphMorphism.identityGraph_eval (printed T R) _ _).mp h).2
  constructor
  · exact fun p q h => Subtype.ext ((he p).symm.trans ((congrArg Subtype.val h).trans (he q)))
  · intro q
    let p : Obj T M (printed T R) := ⟨q.val,(certificate_carrier T R M q.val).mpr q.property⟩
    exact ⟨p,Subtype.ext (he p)⟩

def postfixIso : CategoryTheory.Iso (C := PredicateCategory T) (printed T R) (derivationAlgebra T R).a.left :=
  carrierIso T R ≪≫ (wordIso T R).symm

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
