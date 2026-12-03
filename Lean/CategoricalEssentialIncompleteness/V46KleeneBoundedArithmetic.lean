/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveValues
public import CategoricalEssentialIncompleteness.V46KleeneInterpretationSoundnessPA

/-! # Numerical definitions for the bounded arithmetic witness test

A vector function is paired with its definition by primitive recursion. Its
interpretation in a model of PA is computed by that definition. The recursion
equations and definable induction give the arithmetic operations on every
element of the model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.BoundedArithmetic
open PrimitiveRecursiveEquations

abbrev Program (n : ℕ) := Σ f : List.Vector ℕ n → ℕ, Definition f

def projection {n : ℕ} (i : Fin n) : Program n := ⟨_, .projection i⟩

def compose {m n : ℕ} (d : Program n) (args : Fin n → Program m) : Program m :=
  ⟨_, .composition d.2 (fun i => (args i).2)⟩

def recurse {n : ℕ} (d : Program n) (step : Program (n+2)) : Program (n+1) :=
  ⟨_, .recursion d.2 step.2⟩

def zero {n : ℕ} : Program n := compose ⟨_, .zero⟩ Fin.elim0
def successor : Program 1 := ⟨_, .successor⟩
def one {n : ℕ} : Program n := compose successor ![zero]
def add : Program 2 := recurse (projection 0) (compose successor ![projection 1])
def mul : Program 2 := recurse zero (compose add ![projection 1, projection 2])
def pred : Program 1 := recurse zero (projection 0)
def subFrom : Program 2 := recurse (projection 0) (compose pred ![projection 1])
def isZero : Program 1 := recurse one zero
def isLess : Program 2 := compose isZero ![compose isZero ![subFrom]]
def isEqual : Program 2 := compose isZero
  ![compose add ![subFrom, compose subFrom ![projection 1, projection 0]]]

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance codeISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def run {n : ℕ} (d : Program n) (v : Fin n → M) : M := value d.2 (List.ofFn v)

@[simp] theorem run_projection {n : ℕ} (i : Fin n) (v : Fin n → M) :
    run (projection i) v=v i := by
  simp [run,projection,value_projection i _ (List.length_ofFn (f:=v))]

@[simp] theorem run_compose {m n : ℕ} (d : Program n) (u : Fin n → Program m) (v : Fin m → M) :
    run (compose d u) v=run d (fun i => run (u i) v) :=
  value_composition _ _ _

theorem run_unary {n : ℕ} (d : Program 1) (a : Program n) (v : Fin n → M) :
    run (compose d ![a]) v=run d ![run a v] := by
  rw [run_compose]
  apply congrArg (run d)
  funext i
  fin_cases i
  rfl

theorem run_binary {n : ℕ} (d : Program 2) (a b : Program n) (v : Fin n → M) :
    run (compose d ![a,b]) v=run d ![run a v,run b v] := by
  rw [run_compose]
  apply congrArg (run d)
  funext i
  fin_cases i <;> rfl

theorem run_rec_zero {n : ℕ} (d : Program n) (s : Program (n+2)) (v : Fin n → M) :
    run (recurse d s) (0 :> v)=run d v := by
  simpa only [run,recurse,List.ofFn_succ,Matrix.cons_val_zero,Matrix.cons_val_succ] using
    value_recursion_zero d.2 s.2 (List.ofFn v)

theorem run_rec_succ {n : ℕ} (d : Program n) (s : Program (n+2)) (v : Fin n → M) (k : M) :
    run (recurse d s) ((k+1) :> v)=run s (k :> run (recurse d s) (k :> v) :> v) := by
  simpa only [run,recurse,List.ofFn_succ,Matrix.cons_val_zero,Matrix.cons_val_succ] using
    value_recursion_succ d.2 s.2 k (List.ofFn v)

@[simp] theorem run_zero {n : ℕ} (v : Fin n → M) : run zero v=0 := by
  rw [zero,run_compose]
  exact value_zero _

@[simp] theorem run_successor (v : Fin 1 → M) : run successor v=v 0+1 := by
  simp [run,successor,List.ofFn_succ]

@[simp] theorem run_one {n : ℕ} (v : Fin n → M) : run one v=1 := by simp [one]

def leadingGraph {n : ℕ} (d : Program (n+1)) (v : Fin n → M) : ArithmeticSemiformula M 2 :=
  let G : 𝚺₁.Semiformula M 2 := (valueCode d.2).graph.rew Rew.emb
  let P : 𝚺₀.Semiformula M 3 := pairDef.rew Rew.emb
  let tail := pack (List.ofFn v)
  “y k. ∃ u, !P.val u k &tail ∧ !G.val y u”

@[simp] theorem leadingGraph_eval {n : ℕ} (d : Program (n+1)) (v : Fin n → M) (y k : M) :
    (leadingGraph d v).Eval ![y,k] id ↔ y=run d (k :> v) := by
  simp [leadingGraph,run,value,List.ofFn_succ,pack,pair_defined.iff]

theorem run_induction {n : ℕ} (d : Program (n+1)) (v : Fin n → M)
    (T : ArithmeticSemiformula M 2) (f : M → M)
    (ht : ∀ y k : M, T.Eval ![y,k] id ↔ y=f k)
    (h0 : run d (0 :> v)=f 0)
    (hs : ∀ k, run d (k :> v)=f k → run d ((k+1) :> v)=f (k+1)) (k : M) :
    run d (k :> v)=f k := by
  let G := leadingGraph d v
  let A : ArithmeticSemiformula M 1 := “k. ∃ y, !G y k ∧ !T y k”
  have hA (j : M) : A.Eval ![j] id ↔ run d (j :> v)=f j := by
    simp [A,G,ht]
  exact PrimeCoordinates.DeductionSoundness.formula_induction A hA h0 hs k

@[simp] theorem run_add (a b : M) : run add ![a,b]=a+b := by
  apply run_induction add ![b] (“y k. y=k+&b”) (fun k => k+b) (by simp)
  · simp [add,run_rec_zero]
  · intro k ih
    rw [add,run_rec_succ,run_unary,run_successor,run_projection]
    change run add (k :> ![b])+1=(k+1)+b
    rw [ih,add_right_comm]

@[simp] theorem run_mul (a b : M) : run mul ![a,b]=a*b := by
  apply run_induction mul ![b] (“y k. y=k*&b”) (fun k => k*b) (by simp)
  · simp [mul,run_rec_zero]
  · intro k ih
    rw [mul,run_rec_succ,run_binary,run_add,run_projection,run_projection]
    change run mul (k :> ![b])+b=(k+1)*b
    rw [ih,add_mul,one_mul]

@[simp] theorem run_pred (a : M) : run pred ![a]=a-1 := by
  rcases zero_or_succ a with rfl | ⟨k,rfl⟩
  · simp [pred,run_rec_zero]
  · simp [pred,run_rec_succ]

@[simp] theorem run_subFrom (a b : M) : run subFrom ![a,b]=b-a := by
  let S : 𝚺₀.Semiformula M 3 := subDef.rew Rew.emb
  apply run_induction subFrom ![b] (“y k. !S.val y &b k”) (fun k => b-k)
    (by simp [S,sub_defined.iff])
  · simp [subFrom,run_rec_zero]
  · intro k ih
    rw [subFrom,run_rec_succ,run_unary,run_pred,run_projection]
    change run subFrom (k :> ![b])-1=b-(k+1)
    rw [ih,FFL.FirstOrder.Arithmetic.sub_sub]

def bit (p : Prop) : M := by
  classical
  exact if p then 1 else 0

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[simp] theorem bit_true : bit (M:=M) True=1 := by simp [bit]
omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[simp] theorem bit_false : bit (M:=M) False=0 := by simp [bit]

@[simp] theorem run_isZero (a : M) : run isZero ![a]=bit (a=0) := by
  rcases zero_or_succ a with rfl | ⟨k,rfl⟩
  · simp [isZero,run_rec_zero,bit]
  · simp [isZero,run_rec_succ,bit,ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one k))]

@[simp] theorem run_isLess (a b : M) : run isLess ![a,b]=bit (a<b) := by
  rw [isLess,run_unary,run_unary,run_subFrom,run_isZero,run_isZero]
  by_cases h : a<b
  · simp [bit,h,sub_eq_zero_iff_le,not_le.mpr h]
  · simp [bit,h,sub_eq_zero_iff_le,le_of_not_gt h]

@[simp] theorem run_isEqual (a b : M) : run isEqual ![a,b]=bit (a=b) := by
  rw [isEqual,run_unary,run_binary,run_binary]
  simp only [run_isZero,run_add,run_subFrom,run_projection,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply congrArg (bit (M := M))
  apply propext
  simp only [add_eq_zero,sub_eq_zero_iff_le]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational.BoundedArithmetic
