/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationPostorder
public import CategoricalEssentialIncompleteness.V46OccurrenceAssignments

/-! # Restriction and concatenation of occurrence assignments

A certificate for a node consists of certificates for its ordered children and
an admissible value at the parent. The parent occupies the last position. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open SyntacticSyntax.Words
open scoped Classical
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem all_joinVectors (Q : M → Prop) (n : ℕ) (x : Fin n → M) :
    All Q (joinVectors n x) ↔ ∀ k,All Q (x k) := by
  induction n with
  | zero => simp [joinVectors]
  | succ n ih => simp [joinVectors,all_append,ih,Fin.forall_fin_succ,Fin.tail]

theorem certificate_node (q : Relation) {i N : ℕ} (hi : i ≤ N) (r : M) (x : Fin i → M) :
    (certificate N q).val.Evalb ![node i r x] ↔
      (∀ k,(certificate N q).val.Evalb ![x k]) ∧ ∃ z : M,q.val.Evalb ![node i r x,z] := by
  simp only [certificate_eval,occurrence_node hi]
  by_cases h : ∀ k,occurrenceVector N (x k) ≠ 0
  · simp [h,concat_ne_zero,all_concat,all_joinVectors]
  · simp only [ite_eq_right h,ne_eq,not_true_eq_false,false_and,false_iff]
    rintro ⟨hc,_⟩
    exact h (fun k => (hc k).1)

theorem occurrence_last (N : ℕ) {d : M} (hd : occurrenceVector N d ≠ 0) :
    nth (occurrenceVector N d) (len (occurrenceVector N d) - 1) = d := by
  obtain ⟨i,r,x,rfl⟩ := occurrence_cases N hd
  rw [occurrence_node (Nat.le_of_lt_succ i.isLt)] at hd ⊢
  split at hd <;> rename_i h
  · simp [h]
  · contradiction

theorem assigned_root (q : Relation) (N : ℕ) {d s : M} (hd : occurrenceVector N d ≠ 0)
    (hs : (assigned q).val.Evalb ![s,occurrenceVector N d]) :
    q.val.Evalb ![d,ExponentialLists.entry s (ExponentialLists.length s - 1)] := by
  obtain ⟨hl,hs⟩ := (assigned_eval _ _ _).mp hs
  rw [hl]
  have hp : 0 < len (occurrenceVector N d) := by
    by_contra h
    exact hd (Arithmetic.len_zero_iff_eq_nil.mp (le_antisymm (le_of_not_gt h) (by simp)))
  have hi : len (occurrenceVector N d) - 1 < len (occurrenceVector N d) :=
    tsub_lt_self hp (by simp)
  simpa only [occurrence_last N hd] using hs _ hi

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
