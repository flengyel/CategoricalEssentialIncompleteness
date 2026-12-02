/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationTraversalArithmetic
public import CategoricalEssentialIncompleteness.V46ExponentialListMembership

/-! # One assigned conclusion for every tree occurrence

An exponential sequence assigns a number to each entry of the occurrence
vector. PA collects the witnesses for any specified binary Sigma-one relation,
including when the vector has nonstandard length. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open SyntacticSyntax.Words

abbrev Relation := 𝚺₁.Semisentence 2

def assigned (q : Relation) : Relation := let L := ExponentialLists.lengthGraph; let E := ExponentialLists.entryGraph
  .mkSigma “s w. ∃ l, !lenDef.val l w ∧ !L.val l s ∧
    ∀ i < l, ∃ x y, !nthDef.val x w i ∧ !E.val y s i ∧ !q.val x y”

def certificate (N : ℕ) (q : Relation) : 𝚺₁.Semisentence 1 := let V := occurrenceGraph N; let A := assigned q
  .mkSigma “d. ∃ w s, !V.val w d ∧ w ≠ 0 ∧ !A.val s w”

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem assigned_eval (q : Relation) (s w : M) :
    (assigned q).val.Evalb ![s,w] ↔ ExponentialLists.length s = len w ∧
      ∀ i < len w,q.val.Evalb ![nth w i,ExponentialLists.entry s i] := by
  simp [assigned,eq_comm]

def All (Q : M → Prop) (w : M) : Prop := ∀ i < len w,Q (nth w i)

theorem assignments_exist (q : Relation) (w : M) :
    (∃ s : M,(assigned q).val.Evalb ![s,w]) ↔ All (fun x => ∃ y : M,q.val.Evalb ![x,y]) w := by
  constructor
  · rintro ⟨s,hs⟩ i hi
    exact ⟨_,((assigned_eval q s w).mp hs).2 i hi⟩
  · intro h
    have hd : 𝚺₁-Relation (fun i y : M => q.val.Evalb ![nth w i,y]) := by
      let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
      let Q : 𝚺₁.Semiformula M 2 := q.rew Rew.emb
      refine ⟨.mkSigma “i y. ∃ x, !N.val x &w i ∧ !Q.val x y”,?_⟩
      intro v
      simp [N,Q]
    obtain ⟨s,hs,hq⟩ := sigmaOne_skolem_vec hd h
    refine ⟨ExponentialLists.encode s,(assigned_eval _ _ _).mpr ?_⟩
    simpa only [ExponentialLists.length_encode,ExponentialLists.entry_encode] using And.intro hs hq

theorem certificate_eval (N : ℕ) (q : Relation) (d : M) :
    (certificate N q).val.Evalb ![d] ↔ occurrenceVector N d ≠ 0 ∧
      All (fun x => ∃ y : M,q.val.Evalb ![x,y]) (occurrenceVector N d) := by
  simpa only [← assignments_exist] using show
    (certificate N q).val.Evalb ![d] ↔ occurrenceVector N d ≠ 0 ∧
      ∃ s : M,(assigned q).val.Evalb ![s,occurrenceVector N d] by simp [certificate]

theorem all_append (Q : M → Prop) (a b : M) : All Q (append a b) ↔ All Q a ∧ All Q b := by
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← nth_append_left a b i hi]
      exact h i (by rw [len_append]; exact lt_of_lt_of_le hi (by simp))
    · intro i hi
      rw [← nth_append_right a b i]
      exact h _ (by simpa using hi)
  · rintro ⟨ha,hb⟩ i hi
    rw [len_append] at hi
    by_cases h : i < len a
    · rw [nth_append_left _ _ _ h]
      exact ha i h
    · obtain ⟨j,rfl⟩ := exists_add_of_le (le_of_not_gt h)
      rw [nth_append_right]
      exact hb j (by simpa using hi)

@[simp] theorem all_zero (Q : M → Prop) : All Q 0 := by simp [All]

theorem all_concat (Q : M → Prop) (w x : M) : All Q (concat w x) ↔ All Q w ∧ Q x := by
  rw [← append_singleton,all_append]
  have h : All Q (adjoin x 0) ↔ Q x := by
    constructor
    · intro h
      simpa using h 0 (by simp)
    · intro h i hi
      have : i=0 := Arithmetic.lt_one_iff_eq_zero.mp (by simpa using hi)
      simpa only [this,nth_adjoin_zero] using h
  rw [h]

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
