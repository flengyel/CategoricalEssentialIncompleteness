/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedArithmetic

/-! # Primitive recursion for bounded quantification in PA

The accumulator at stage k tests every argument below k. The induction
formula uses the arithmetic graph of the operand, with its parameters fixed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.BoundedArithmetic

def negate {n : ℕ} (d : Program n) : Program n := compose isZero ![d]
def conjoin {n : ℕ} (d e : Program n) : Program n := compose mul ![d,e]
def disjoin {n : ℕ} (d e : Program n) : Program n := negate (conjoin (negate d) (negate e))

def skipAccumulator {n : ℕ} : Fin (n+1) → Fin (n+2) :=
  Fin.cases 0 (fun i => i.succ.succ)

def scan {n : ℕ} (d : Program (n+1)) : Program (n+1) :=
  let operand := compose d (fun i => projection (skipAccumulator i))
  let test := compose isEqual ![operand,one]
  recurse one (compose mul ![projection 1,test])

def boundedAll {n : ℕ} (t : Program n) (d : Program (n+1)) : Program n :=
  compose (scan d) (t :> fun i => projection i)

def boundedExists {n : ℕ} (t : Program n) (d : Program (n+1)) : Program n :=
  negate (boundedAll t (negate d))

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem bit_congr {p q : Prop} (h : p ↔ q) : bit (M:=M) p=bit q := congrArg _ (propext h)

@[simp] theorem bit_eq_one {p : Prop} : bit (M:=M) p=1 ↔ p := by
  classical
  by_cases h : p <;> simp [bit,h]

theorem run_negate {n : ℕ} {d : Program n} {v : Fin n → M} {p : Prop}
    (h : run d v=bit p) : run (negate d) v=bit (¬p) := by
  rw [negate,run_unary,run_isZero,h]
  by_cases hp : p <;> simp [bit,hp]

theorem run_conjoin {n : ℕ} {d e : Program n} {v : Fin n → M} {p q : Prop}
    (hp : run d v=bit p) (hq : run e v=bit q) : run (conjoin d e) v=bit (p ∧ q) := by
  rw [conjoin,run_binary,run_mul,hp,hq]
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b]

theorem run_disjoin {n : ℕ} {d e : Program n} {v : Fin n → M} {p q : Prop}
    (hp : run d v=bit p) (hq : run e v=bit q) : run (disjoin d e) v=bit (p ∨ q) := by
  apply (run_negate (run_conjoin (run_negate hp) (run_negate hq))).trans
  apply bit_congr
  tauto

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem skip_eval {n : ℕ} (k a : M) (v : Fin n → M) :
    (fun i => (k :> a :> v) (skipAccumulator i))=(k :> v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem scan_zero {n : ℕ} (d : Program (n+1)) (v : Fin n → M) :
    run (scan d) (0 :> v)=1 := by
  rw [scan,run_rec_zero,run_one]

private theorem scan_succ {n : ℕ} (d : Program (n+1)) (v : Fin n → M) (k : M) :
    run (scan d) ((k+1) :> v)=run (scan d) (k :> v)*bit (run d (k :> v)=1) := by
  rw [scan,run_rec_succ,run_binary,run_mul,run_projection,run_binary,run_isEqual,run_one,run_compose]
  simp only [run_projection,skip_eval,Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem forall_succ (p : M → Prop) (k : M) :
    (∀ j<k+1, p j) ↔ (∀ j<k, p j) ∧ p k := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (hj.trans (lt_add_one k)),h k (lt_add_one k)⟩
  · rintro ⟨h,hk⟩ j hj
    rcases (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hj).lt_or_eq with hlt | rfl
    · exact h j hlt
    · exact hk

theorem run_scan {n : ℕ} (d : Program (n+1)) (v : Fin n → M) (k : M) :
    run (scan d) (k :> v)=bit (∀ j<k, run d (j :> v)=1) := by
  classical
  let V := leadingGraph d v
  let T : ArithmeticSemiformula M 2 :=
    “y k. ((∀ j<k, !V 1 j) ∧ y=1) ∨ ((¬∀ j<k, !V 1 j) ∧ y=0)”
  have ht (y k : M) : T.Eval ![y,k] id ↔ y=bit (∀ j<k,run d (j :> v)=1) := by
    have he : T.Eval ![y,k] id ↔
        ((∀ j<k, run d (j :> v)=1) ∧ y=1) ∨ ((¬∀ j<k, run d (j :> v)=1) ∧ y=0) := by
      simp [T,V,eq_comm (a:=(1:M))]
    rw [he]
    by_cases h : ∀ j<k,run d (j :> v)=1
    · rw [bit,ite_eq_left h]
      exact ⟨fun h' => h'.elim And.right (fun h₀ => (h₀.1 h).elim), fun hy => .inl ⟨h,hy⟩⟩
    · rw [bit,ite_eq_right h]
      exact ⟨fun h' => h'.elim (fun h₁ => (h h₁.1).elim) And.right, fun hy => .inr ⟨h,hy⟩⟩
  apply run_induction (scan d) v T _ ht
  · simp [scan_zero,bit]
  · intro j ih
    rw [scan_succ,ih,(forall_succ _ j)]
    have product (p q : Prop) : bit (M:=M) p * bit q=bit (p ∧ q) := by
      by_cases a : p <;> by_cases b : q <;> simp [bit,a,b]
    exact product _ _

theorem run_boundedAll {n : ℕ} (t : Program n) (d : Program (n+1)) (v : Fin n → M) :
    run (boundedAll t d) v=bit (∀ j<run t v,run d (j :> v)=1) := by
  rw [boundedAll,run_compose]
  have e : (fun i => run ((t :> fun j => projection j) i) v)=(run t v :> v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact run_projection j v
  rw [e,run_scan]

theorem all_spec {n : ℕ} (t : Program n) (d : Program (n+1)) (v : Fin n → M)
    (p : M → Prop) (hp : ∀ j,run d (j :> v)=bit (p j)) :
    run (boundedAll t d) v=bit (∀ j<run t v,p j) := by
  rw [run_boundedAll]
  apply bit_congr
  simp [hp]

theorem exists_spec {n : ℕ} (t : Program n) (d : Program (n+1)) (v : Fin n → M)
    (p : M → Prop) (hp : ∀ j,run d (j :> v)=bit (p j)) :
    run (boundedExists t d) v=bit (∃ j<run t v,p j) := by
  apply (run_negate (all_spec t (negate d) v (fun j => ¬p j) (fun j => run_negate (hp j)))).trans
  apply bit_congr
  push Not
  rfl

end CategoricalEssentialIncompleteness.V46.KleeneEquational.BoundedArithmetic
