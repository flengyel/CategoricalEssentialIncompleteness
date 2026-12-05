/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46OccurrenceAssignments

/-! # One sequence of witnesses for all occurrence tests

The bounded matrix for a pair consisting of a node and its assigned
conclusion records the witnesses for that row's Sigma-one conditions.
PA collects its witnesses in an exponential sequence of the same length. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal

def row (q : Relation) : 𝚺₁.Semisentence 1 :=
  .mkSigma “t. ∃ x z, !pairDef.val t x z ∧ !q.val x z”

def witnessed (q : Relation) : Relation := let L := ExponentialLists.lengthGraph; let E := ExponentialLists.entryGraph
  let R := FiniteSigmaOne.witnessMatrix (row q)
  .mkSigma “s w. ∃ b l, !lenDef.val l w ∧ !L.val l s ∧ !L.val l b ∧
    ∀ i < l, ∃ x z t y, !nthDef.val x w i ∧ !E.val z s i ∧ !pairDef.val t x z ∧
      !E.val y b i ∧ !R.val y t”

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp] theorem row_pair (q : Relation) (x z : M) :
    (row q).val.Evalb ![Arithmetic.pair x z] ↔ q.val.Evalb ![x,z] := by
  simp [row,pair_defined.iff]

theorem witnessed_iff (q : Relation) (s w : M) :
    (witnessed q).val.Evalb ![s,w] ↔ (assigned q).val.Evalb ![s,w] := by
  let R := FiniteSigmaOne.witnessMatrix (row q)
  let test (i y : M) := R.val.Evalb ![y,Arithmetic.pair (nth w i) (ExponentialLists.entry s i)]
  have he : (witnessed q).val.Evalb ![s,w] ↔
      ∃ b : M,len w = ExponentialLists.length s ∧ len w = ExponentialLists.length b ∧
      ∀ i < len w,test i (ExponentialLists.entry b i) := by simp [witnessed,R,test,pair_defined.iff]
  rw [he,assigned_eval]
  have hq (i : M) : q.val.Evalb ![nth w i,ExponentialLists.entry s i] ↔ ∃ y : M,test i y :=
    (row_pair q _ _).symm.trans (FiniteSigmaOne.witnessMatrix_eval (row q) _)
  constructor
  · rintro ⟨b,hs,_,hb⟩
    exact ⟨hs.symm,fun i hi => (hq i).mpr ⟨_,hb i hi⟩⟩
  · rintro ⟨hs,h⟩
    have hd : 𝚺₁-Relation test := by
      let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
      let E : 𝚺₁.Semiformula M 3 := ExponentialLists.entryGraph.rew Rew.emb
      let A : 𝚺₀.Semiformula M 2 := R.rew Rew.emb
      let P : 𝚺₀.Semiformula M 3 := pairDef.rew Rew.emb
      refine ⟨.mkSigma “i y. ∃ x z t, !N.val x &w i ∧ !E.val z &s i ∧ !P.val t x z ∧ !A.val y t”,?_⟩
      intro e
      simp [N,E,A,P,test,pair_defined.iff]
    obtain ⟨b,hb,ha⟩ := sigmaOne_skolem_vec hd (fun i hi => (hq i).mp (h i hi))
    exact ⟨ExponentialLists.encode b,hs.symm,by simpa using hb.symm,by simpa using ha⟩

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
