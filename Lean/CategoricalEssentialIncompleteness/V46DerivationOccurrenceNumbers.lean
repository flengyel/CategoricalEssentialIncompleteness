/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationPostorder

/-! # The arithmetic occurrence vector on natural numbers

Coding the output of the primitive-recursive traversal gives precisely the
standard interpretation of the arithmetic occurrence vector. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open TupleCoding SyntacticSyntax.Words
open scoped Classical

def vectorOfList : List ℕ → ℕ
  | [] => 0
  | x::l => adjoin x (vectorOfList l)

@[simp] theorem vectorOfList_nil {l : List ℕ} : vectorOfList l = 0 ↔ l=[] := by
  cases l with
  | nil => simp [vectorOfList]
  | cons x l =>
    have h : (adjoin x (vectorOfList l) : ℕ) ≠ 0 := by
      intro e
      have h := congrArg (len (V := ℕ)) e
      simp at h
    simp [vectorOfList,h]

theorem vectorOfList_append (a b : List ℕ) : vectorOfList (a++b) = append (vectorOfList a) (vectorOfList b) := by
  induction a with
  | nil => simp [vectorOfList]
  | cons x a ih => simp [vectorOfList,ih]

theorem vectorOfList_flatten (n : ℕ) (x : Fin n → List ℕ) :
    vectorOfList (List.ofFn x).flatten = joinVectors n (fun k => vectorOfList (x k)) := by
  induction n with
  | zero => simp [vectorOfList,joinVectors]
  | succ n ih =>
    simp [List.ofFn_succ,List.flatten_cons,vectorOfList_append,ih,joinVectors]
    rfl

theorem visit_cases (N d : ℕ) (h : visit N d ≠ []) :
    ∃ (i : Fin (N+1)) (r : ℕ) (x : Fin i.val → ℕ),d = node i.val r x := by
  have hs : LocalShape N d := by
    by_contra he
    rw [visit_eq] at h
    simp [finish,he] at h
  obtain ⟨hn,hi,ht⟩ := hs
  let a := arity d
  let r := label d
  let t := payload d
  have hd : d = raw a r t := by
    change d = ExponentialPairing.code (ExponentialPairing.first d.pred)
      (ExponentialPairing.code (ExponentialPairing.first (ExponentialPairing.second d.pred))
        (ExponentialPairing.second (ExponentialPairing.second d.pred))) + 1
    rw [ExponentialPairing.code_first_second,ExponentialPairing.code_first_second]
    exact (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)).symm
  have repr (m : ℕ) (ht' : m ≠ 0 ∨ t=0) : ∃ x : Fin m → ℕ,raw m r t = node m r x := by
    cases m with
    | zero =>
      refine ⟨Fin.elim0,?_⟩
      rw [ht'.resolve_left (by simp)]
      rfl
    | succ n =>
      refine ⟨TupleCoding.coordinates .exponential .right n t,?_⟩
      change raw _ _ _ = raw _ _ (pack _ .right n _)
      rw [pack_coordinates]
      simp
  obtain ⟨x,hx⟩ := repr a ht
  exact ⟨⟨a,Nat.lt_succ_of_le hi⟩,r,x,hd.trans hx⟩

theorem occurrence_nat (N d : ℕ) : occurrenceVector N d = vectorOfList (visit N d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hm : ∃ (i : Fin (N+1)) (r : ℕ) (x : Fin i.val → ℕ),d=node i.val r x
    · obtain ⟨i,r,x,rfl⟩ := hm
      have hi := Nat.le_of_lt_succ i.isLt
      have hc (k : Fin i.val) := ih (x k) (child_lt_node i.val r x k)
      rw [occurrence_node hi,visit_node hi]
      have hn : (∀ k,occurrenceVector N (x k) ≠ 0) ↔ [] ∉ (List.ofFn x).map (visit N) := by
        simp only [hc,ne_eq,vectorOfList_nil]
        simp
      by_cases ha : ∀ k,occurrenceVector N (x k) ≠ 0
      · rw [ite_eq_left ha,ite_eq_left (hn.mp ha),vectorOfList_append,List.map_ofFn,vectorOfList_flatten]
        simp only [hc,vectorOfList,append_singleton,Function.comp_def]
      · rw [ite_eq_right ha,ite_eq_right (mt hn.mpr ha)]
        rfl
    · have hd := not_imp_comm.mp (occurrence_cases (M := ℕ) N (d:=d)) hm
      have hv := not_imp_comm.mp (visit_cases N d) hm
      rw [hd,hv]
      rfl

theorem shape_primrec (N : ℕ) : PrimrecPred fun d : ℕ => occurrenceVector N d ≠ 0 := by
  have hp := (Primrec.eq.comp (visit_primrec N) (Primrec.const [])).not
  apply hp.of_eq
  intro d
  simp [occurrence_nat]

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
