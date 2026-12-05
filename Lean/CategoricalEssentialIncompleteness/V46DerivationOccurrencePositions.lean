/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceSearch

/-! # Child positions in a sequence of occurrence conclusions

The traversal of each ordered child occupies a contiguous interval before the
parent. Reading the conclusions at the ends of those intervals gives the exact
tuple used by the premise program. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.ConcreteEvaluator
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open TupleCoding SyntacticSyntax.Words
open scoped Classical
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def offset : (n : ℕ) → (Fin n → M) → Fin n → M
  | 0,_,k => k.elim0
  | n+1,x,k => Fin.cases 0 (fun j => len (x 0) + offset n (Fin.tail x) j) k

theorem child_interval (n : ℕ) (x : Fin n → M) (k : Fin n) (i : M) (hi : i < len (x k)) :
    offset n x k + i < len (joinVectors n x) ∧ nth (joinVectors n x) (offset n x k + i) = nth (x k) i := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.cases with
    | zero =>
      simp only [offset,Fin.cases_zero,zero_add,joinVectors,len_append]
      exact ⟨lt_of_lt_of_le hi (by simp),nth_append_left _ _ _ hi⟩
    | succ k =>
      obtain ⟨hlt,hval⟩ := ih (Fin.tail x) k hi
      simp only [offset,Fin.cases_succ,joinVectors,len_append,add_assoc,nth_append_right]
      exact ⟨by simpa using hlt,hval⟩

def childLast (N n : ℕ) (x : Fin n → M) (k : Fin n) : M :=
  offset n (fun j => occurrenceVector N (x j)) k + (len (occurrenceVector N (x k)) - 1)

theorem childLast_value {N n : ℕ} (hn : n≤N) (r : M) (x : Fin n → M)
    (hd : occurrenceVector N (node n r x) ≠ 0) (k : Fin n) :
    childLast N n x k < len (occurrenceVector N (node n r x)) - 1 ∧
      nth (occurrenceVector N (node n r x)) (childLast N n x k) = x k := by
  have hc : ∀ k, occurrenceVector N (x k) ≠ 0 := by
    by_contra he
    rw [occurrence_node hn,ite_eq_right he] at hd
    exact hd rfl
  have hp : 0 < len (occurrenceVector N (x k)) :=
    pos_iff_ne_zero.mpr (fun h => hc k (len_zero_iff_eq_nil.mp h))
  obtain ⟨hi,he⟩ := child_interval n (fun j => occurrenceVector N (x j)) k _
    (tsub_lt_self hp (show (0:M) < 1 by simp))
  rw [occurrence_node hn,ite_eq_left hc,len_concat,add_tsub_cancel_right]
  exact ⟨hi,(concat_nth_lt _ _ hi).trans (he.trans (occurrence_last N (hc k)))⟩

theorem record_output {N : ℕ} (c : Fin (N+1) → 𝚺₁.Semisentence 1) (u v : Fin (N+1) → ℕ)
    {d z : M} (h : (record c u v).val.Evalb ![d,z]) : (output v).val.Evalb ![d,z] := by
  obtain ⟨i,hr⟩ := (select_eval _ _).mp h
  obtain ⟨ht,hb⟩ := (withLabel_eval _ _ _ _).mp hr
  apply (select_eval _ _).mpr
  refine ⟨i,(withLabel_eval _ _ _ _).mpr ⟨ht,?_⟩⟩
  simpa using ((recordBranch_eval _ _ _ _ _ _ _).mp hb).2.1

theorem assigned_premises {N : ℕ} (c : Fin (N+1) → 𝚺₁.Semisentence 1) (u v : Fin (N+1) → ℕ)
    (i : Fin (N+1)) (r s : M) (x : Fin i.val → M)
    (hd : occurrenceVector N (node i.val r x) ≠ 0)
    (hs : (assigned (record c u v)).val.Evalb ![s,occurrenceVector N (node i.val r x)]) :
    (c i).val.Evalb ![r] ∧
      (eventualGraph (v i)).val.Evalb ![r,ExponentialLists.entry s (ExponentialLists.length s - 1)] ∧
      (eventualGraph (u i)).val.Evalb ![r,tuple .exponential .right i.val
        (fun k => ExponentialLists.entry s (childLast N i.val x k))] := by
  obtain ⟨hc,hv,z,hp,ht⟩ := (record_node c u v i r x _).mp (assigned_root _ N hd hs)
  refine ⟨hc,hv,?_⟩
  have he (k : Fin i.val) : z k = ExponentialLists.entry s (childLast N i.val x k) := by
    obtain ⟨hi,hx⟩ := childLast_value (Nat.le_of_lt_succ i.isLt) r x hd k
    have hr := ((assigned_eval _ _ _).mp hs).2 _ (lt_of_lt_of_le hi tsub_le_self)
    rw [hx] at hr
    exact output_functional v _ _ _ (ht k) (record_output c u v hr)
  simpa only [funext he] using hp

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
