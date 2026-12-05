/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationPostorder
public import CategoricalEssentialIncompleteness.V46OccurrenceAssignments

/-! # The rule tests at an occurrence in Lemma 6.8

The conclusion program reads the label at the root. The premise program
returns a right-associated exponential tuple. Each coordinate must agree
with the conclusion computed at the corresponding child root. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.ConcreteEvaluator
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open TupleCoding
open scoped Classical

def select {n k : ℕ} (p : Fin k → 𝚺₁.Semisentence n) : 𝚺₁.Semisentence n :=
  .mkSigma (Finset.udisj fun i => (p i).val) (by
    simp only [Hierarchy.finset_udisj_iff]
    exact fun i => (p i).sigma_prop)

def withLabel (i : ℕ) (p : 𝚺₁.Semisentence 3) : Relation :=
  .mkSigma “d z. ∃ r, !(tag.graph).val !!(FiniteSigmaOne.numeralTerm i) 0 d ∧
    !(nodeLabel.graph).val r 0 d ∧ !p.val d r z”

def output {N : ℕ} (v : Fin (N+1) → ℕ) : Relation :=
  select (fun i => withLabel i.val (.mkSigma “d r z. !(eventualGraph (v i)).val r z”))

def orderedValues (n : ℕ) (q : Relation) : Relation := let D := (conversion .exponential .right .square .left n).graph
  let Q := tupleGraph q n
  .mkSigma “d t. ∃ a b x, !(nodePayload.graph).val x 0 d ∧ !D.val x a ∧ !D.val t b ∧ !Q.val a b”

def recordBranch (c : 𝚺₁.Semisentence 1) (u v : ℕ) (b : Relation) : 𝚺₁.Semisentence 3 :=
  .mkSigma “d r z. !c.val r ∧ !(eventualGraph v).val r z ∧ ∃ t, !(eventualGraph u).val r t ∧ !b.val d t”

def record {N : ℕ} (c : Fin (N+1) → 𝚺₁.Semisentence 1) (u v : Fin (N+1) → ℕ) : Relation :=
  select (fun i => withLabel i.val (recordBranch (c i) (u i) (v i) (orderedValues i.val (output v))))

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[simp] theorem select_eval {n k : ℕ} (p : Fin k → 𝚺₁.Semisentence n) (e : Fin n → M) :
    (select p).val.Evalb e ↔ ∃ i,(p i).val.Evalb e := by simp [select]

theorem withLabel_eval (i : ℕ) (p : 𝚺₁.Semisentence 3) (d z : M) :
    (withLabel i p).val.Evalb ![d,z] ↔
      ORingStructure.numeral i = tag.eval (0:M) d ∧ p.val.Evalb ![d,nodeLabel.eval (0:M) d,z] := by
  simp [withLabel,Expression.graph_eval,FiniteSigmaOne.numeralTerm]

private theorem select_node {N : ℕ} (p : Fin (N+1) → 𝚺₁.Semisentence 3) (i : Fin (N+1))
    (r : M) (x : Fin i.val → M) (z : M) :
    (select (fun j => withLabel j.val (p j))).val.Evalb ![node i.val r x,z] ↔
      (p i).val.Evalb ![node i.val r x,r,z] := by
  change (select _).val.Evalb ![raw _ r _,z] ↔ _
  simp only [select_eval,withLabel_eval,tag_raw,label_raw]
  constructor
  · rintro ⟨j,hj,hp⟩
    have he : j = i := Fin.ext (Arithmetic.nat_cast_inj.mp
      (by simpa only [Arithmetic.numeral_eq_natCast] using hj))
    subst j
    exact hp
  · intro h
    exact ⟨i,rfl,h⟩

@[simp] theorem output_node {N : ℕ} (v : Fin (N+1) → ℕ) (i : Fin (N+1))
    (r : M) (x : Fin i.val → M) (z : M) :
    (output v).val.Evalb ![node i.val r x,z] ↔ (eventualGraph (v i)).val.Evalb ![r,z] := by
  rw [output,select_node]
  simp

theorem output_functional {N : ℕ} (v : Fin (N+1) → ℕ) (d a b : M)
    (ha : (output v).val.Evalb ![d,a]) (hb : (output v).val.Evalb ![d,b]) : a=b := by
  simp only [output,select_eval,withLabel_eval] at ha hb
  obtain ⟨i,hi,ha⟩ := ha
  obtain ⟨j,hj,hb⟩ := hb
  have he : i = j := Fin.ext (Arithmetic.nat_cast_inj.mp
    (by simpa only [Arithmetic.numeral_eq_natCast] using hi.trans hj.symm))
  subst j
  exact eventualGraph_output_unique (v i) _ a b (by simpa using ha) (by simpa using hb)

theorem orderedValues_node (q : Relation) (n : ℕ) (r : M) (x : Fin n → M) (t : M) :
    (orderedValues n q).val.Evalb ![node n r x,t] ↔
      ∃ z : Fin n → M,t = tuple .exponential .right n z ∧ ∀ k,q.val.Evalb ![x k,z k] := by
  let C := conversion .exponential .right .square .left n
  have hs : (orderedValues n q).val.Evalb ![node n r x,t] ↔
      (tupleGraph q n).val.Evalb ![tuple .square .left n x,C.value t] := by
    change (orderedValues n q).val.Evalb ![raw _ r _,t] ↔ _
    simp [orderedValues,Expression.graph_eval,C]
  rw [hs]
  constructor
  · intro h
    obtain ⟨z,hz⟩ : ∃ z : Fin n → M,tuple .square .left n z = C.value t := by
      cases n with
      | zero => exact ⟨Fin.elim0,((tupleGraph_zero _ _ _).mp h).2.symm⟩
      | succ n => exact ⟨_,pack_coordinates .square .left n _⟩
    refine ⟨z,?_,(tupleGraph_coordinates q n x z).mp (hz ▸ h)⟩
    simpa only [C,conversion_tuple,conversion_inverse] using
      (congrArg (conversion .square .left .exponential .right n).value hz).symm
  · rintro ⟨z,rfl,h⟩
    simpa only [C,conversion_tuple] using (tupleGraph_coordinates q n x z).mpr h

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem recordBranch_eval (c : 𝚺₁.Semisentence 1) (u v : ℕ) (b : Relation) (d r z : M) :
    (recordBranch c u v b).val.Evalb ![d,r,z] ↔
      c.val.Evalb ![r] ∧ (eventualGraph v).val.Evalb ![r,z] ∧
      ∃ t : M,(eventualGraph u).val.Evalb ![r,t] ∧ b.val.Evalb ![d,t] := by
  simp [recordBranch]

theorem record_node {N : ℕ} (c : Fin (N+1) → 𝚺₁.Semisentence 1) (u v : Fin (N+1) → ℕ)
    (i : Fin (N+1)) (r : M) (x : Fin i.val → M) (z : M) :
    (record c u v).val.Evalb ![node i.val r x,z] ↔
      (c i).val.Evalb ![r] ∧ (eventualGraph (v i)).val.Evalb ![r,z] ∧
      ∃ a : Fin i.val → M,(eventualGraph (u i)).val.Evalb ![r,tuple .exponential .right i.val a] ∧
        ∀ k,(output v).val.Evalb ![x k,a k] := by
  rw [record,select_node,recordBranch_eval]
  simp only [orderedValues_node]
  constructor
  · rintro ⟨hc,hv,t,ht,a,rfl,ha⟩
    exact ⟨hc,hv,a,ht,ha⟩
  · rintro ⟨hc,hv,a,ht,ha⟩
    exact ⟨hc,hv,_,ht,a,rfl,ha⟩

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
