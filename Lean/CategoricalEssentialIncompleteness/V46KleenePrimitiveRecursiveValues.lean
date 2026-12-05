/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveEquations
public import CategoricalEssentialIncompleteness.V46PrimitiveRecursiveTags

/-! # Arithmetic graphs for the five schemes of primitive recursion

The arguments of a fixed finite arity are paired from the right. In the
recursion clause the step takes the index, the previous value and the
remaining arguments, in that order. The equations hold at every index in
every model of PA.
-/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46.PrimitiveRecursiveTags
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations

def listCode : List Code → Code
  | [] => .zero
  | c :: cs => .pair c (listCode cs)

def projectionCode : ℕ → Code
  | 0 => .left
  | i+1 => .comp (projectionCode i) .right

/-- The primitive recursion operator passes its step a parameter, an index and a previous value. -/
def stepArguments : Code := .pair (.comp .left .right) (.pair (.comp .right .right) .left)

def valueCode {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) : Code := by
  induction d with
  | zero => exact .zero
  | successor => exact .comp .succ .left
  | projection i => exact projectionCode i.val
  | composition _ _ co ci => exact .comp co (listCode (List.ofFn ci))
  | recursion _ _ cb cs => exact .comp (.prec cb (.comp cs stepArguments)) (.pair .right .left)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance valuesISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def pack : List M → M
  | [] => 0
  | a :: xs => ⟪a,pack xs⟫

private theorem interpret_zero (x : M) : interpret .zero x=0 :=
  (zeroGraph_eval x _).mp ((interpret_graph .zero x _).mpr rfl)

private theorem interpret_succ (x : M) : interpret .succ x=x+1 :=
  (succGraph_eval x _).mp ((interpret_graph .succ x _).mpr rfl)

private theorem interpret_left (x : M) : interpret .left x=π₁ x :=
  (leftGraph_eval x _).mp ((interpret_graph .left x _).mpr rfl)

private theorem interpret_right (x : M) : interpret .right x=π₂ x :=
  (rightGraph_eval x _).mp ((interpret_graph .right x _).mpr rfl)

private theorem interpret_pair (a b : Code) (x : M) :
    interpret (.pair a b) x=⟪interpret a x,interpret b x⟫ := by
  apply Eq.symm
  apply (interpret_graph (.pair a b) x _).mp
  exact (pairGraph_eval _ _ x _).mpr
    ⟨_,_,(interpret_graph a x _).mpr rfl,(interpret_graph b x _).mpr rfl,rfl⟩

private theorem interpret_comp (a b : Code) (x : M) :
    interpret (.comp a b) x=interpret a (interpret b x) := by
  apply Eq.symm
  apply (interpret_graph (.comp a b) x _).mp
  exact (compGraph_eval _ _ x _).mpr
    ⟨_,(interpret_graph b x _).mpr rfl,(interpret_graph a _ _).mpr rfl⟩

theorem interpret_listCode (cs : List Code) (x : M) :
    interpret (listCode cs) x=pack (cs.map (fun c => interpret c x)) := by
  induction cs with
  | nil => exact interpret_zero x
  | cons c cs ih => simp only [listCode,interpret_pair,ih,List.map_cons,pack]

theorem interpret_projectionCode (xs : List M) (i : ℕ) (hi : i<xs.length) :
    interpret (projectionCode i) (pack xs)=xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp only [projectionCode,pack,interpret_left,pi₁_pair,List.getElem_cons_zero]
    | succ i =>
      have h : i<xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [projectionCode,pack,interpret_comp,interpret_right,pi₂_pair,
        List.getElem_cons_succ,ih i h]

def value {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (xs : List M) : M :=
  interpret (valueCode d) (pack xs)

@[simp] theorem value_zero (xs : List M) : value .zero xs=0 := interpret_zero _

@[simp] theorem value_successor (x : M) (xs : List M) : value .successor (x::xs)=x+1 := by
  simp only [value,valueCode,pack,interpret_comp,interpret_succ,interpret_left,pi₁_pair]

theorem value_projection {n : ℕ} (i : Fin n) (xs : List M) (h : xs.length=n) :
    value (.projection i) xs=xs[i.val]'(by simpa only [h] using i.isLt) :=
  interpret_projectionCode xs i.val (by simpa only [h] using i.isLt)

theorem value_composition {m n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : Fin n → List.Vector ℕ m → ℕ} (outer : Definition f) (inner : ∀ i, Definition (g i))
    (xs : List M) : value (.composition outer inner) xs=
      value outer (List.ofFn (fun i => value (inner i) xs)) := by
  simp only [value,valueCode,interpret_comp,interpret_listCode,List.map_ofFn,Function.comp_def]

private theorem interpret_stepArguments (params j prev : M) :
    interpret stepArguments ⟪params,⟪j,prev⟫⟫=⟪j,⟪prev,params⟫⟫ := by
  simp only [stepArguments,interpret_comp,interpret_pair,interpret_left,interpret_right,pi₁_pair,pi₂_pair]

theorem value_recursion_zero {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (base : Definition f) (step : Definition g) (xs : List M) :
    value (.recursion base step) (0::xs)=value base xs := by
  simp only [value,valueCode,pack,interpret_comp,interpret_pair,interpret_left,interpret_right,
    pi₁_pair,pi₂_pair,interpret_prec_zero]

theorem value_recursion_succ {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (base : Definition f) (step : Definition g) (j : M) (xs : List M) :
    value (.recursion base step) ((j+1)::xs)=
      value step (j::value (.recursion base step) (j::xs)::xs) := by
  simp only [value,valueCode,pack,interpret_comp,interpret_pair,interpret_left,interpret_right,
    pi₁_pair,pi₂_pair,interpret_prec_succ,interpret_stepArguments]

open List.Vector

/-- On the natural numbers the same definition tree computes its specified vector function. -/
theorem value_nat {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (v : List.Vector ℕ n) :
    value d v.toList=f v := by
  induction d with
  | zero => exact value_zero _
  | successor =>
    rw [toList_singleton,value_successor]
    rfl
  | projection i =>
    change value (.projection i) v.toList=v.get i
    rw [value_projection i _ (toList_length v),get_eq_get_toList]
    rfl
  | @composition m n f g outer inner ho hi =>
    change value (.composition outer inner) v.toList=f (List.Vector.ofFn fun i => g i v)
    rw [value_composition,← ho (List.Vector.ofFn fun i => g i v),toList_ofFn]
    exact congrArg (value outer) (congrArg List.ofFn (funext (fun i => hi i v)))
  | @recursion n f g base step hb hs =>
    have h (j : ℕ) (t : List.Vector ℕ n) :
        value (.recursion base step) (j::t.toList)=
          j.rec (f t) (fun k a => g (k ::ᵥ a ::ᵥ t)) := by
      induction j with
      | zero => exact (value_recursion_zero base step _).trans (hb t)
      | succ j ih =>
        rw [value_recursion_succ,ih]
        exact hs (_ ::ᵥ _ ::ᵥ t)
    have he : v.head ::ᵥ v.tail=v := cons_head_tail _
    have hl := congrArg List.Vector.toList he
    rw [← hl,toList_cons]
    exact h v.head v.tail

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
