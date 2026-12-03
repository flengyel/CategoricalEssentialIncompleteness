/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveValues
public import Mathlib.Data.List.Dedup

/-! # The addresses of the functions in a primitive-recursive definition

A route lists its successive child numbers, beginning at the root. Each
route appearing in the finite definition has an arity, an arithmetic value
code, and a distinct function letter. An initial segment of function letters
is available for adjoining equations.
-/

@[expose] public section
noncomputable section
open CategoricalEssentialIncompleteness.V46.PrimitiveRecursiveTags
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations

structure NodeProfile where
  arity : ℕ
  code : Code

def rawRoutes {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) : List (List ℕ) := by
  induction d with
  | zero => exact [[]]
  | successor => exact [[]]
  | projection _ => exact [[]]
  | @composition _ n _ _ _ _ outer inner =>
    exact [] :: (outer.map (0::·) ++ (List.ofFn (fun j : Fin n => (inner j).map ((j.val+1)::·))).flatten)
  | recursion _ _ base step => exact [] :: (base.map (0::·) ++ step.map (1::·))

def routes {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) : List (List ℕ) := (rawRoutes d).dedup

def profile {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) : List ℕ → NodeProfile := by
  induction d with
  | zero => exact fun _ => ⟨0,valueCode .zero⟩
  | successor => exact fun _ => ⟨1,valueCode .successor⟩
  | @projection n i => exact fun _ => ⟨n,valueCode (.projection i)⟩
  | @composition m n f g outer inner ho hi =>
    exact fun
      | [] => ⟨m,valueCode (.composition outer inner)⟩
      | 0::r => ho r
      | (j+1)::r => if h:j<n then hi ⟨j,h⟩ r else ⟨0,.zero⟩
  | @recursion n f g base step hb hs =>
    exact fun
      | [] => ⟨n+1,valueCode (.recursion base step)⟩
      | 0::r => hb r
      | 1::r => hs r
      | (_+2)::_ => ⟨0,.zero⟩

theorem routes_nodup {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) : (routes d).Nodup :=
  List.nodup_dedup _

@[simp] theorem root_mem_routes {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) : []∈routes d := by
  cases d <;> simp [routes,rawRoutes]

@[simp] theorem profile_root {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) :
    profile d []=⟨n,valueCode d⟩ := by cases d <;> rfl

section Composition
variable {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ}
    (outer : Definition f) (inner : ∀ i, Definition (g i))

theorem outer_mem_routes {r : List ℕ} (hr : r∈routes outer) : 0::r∈routes (.composition outer inner) := by
  have h : r∈rawRoutes outer := by simpa only [routes,List.mem_dedup] using hr
  simp only [routes,List.mem_dedup,rawRoutes,List.mem_cons,List.mem_append]
  exact .inr (.inl (List.mem_map.mpr ⟨r,h,rfl⟩))

theorem inner_mem_routes (i : Fin n) {r : List ℕ} (hr : r∈routes (inner i)) :
    (i.val+1)::r∈routes (.composition outer inner) := by
  have h : r∈rawRoutes (inner i) := by simpa only [routes,List.mem_dedup] using hr
  simp only [routes,List.mem_dedup,rawRoutes,List.mem_cons,List.mem_append]
  exact .inr (.inr (List.mem_flatten.mpr
    ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_map.mpr ⟨r,h,rfl⟩⟩))

@[simp] theorem profile_outer (r : List ℕ) :
    profile (.composition outer inner) (0::r)=profile outer r := rfl

@[simp] theorem profile_inner (i : Fin n) (r : List ℕ) :
    profile (.composition outer inner) ((i.val+1)::r)=profile (inner i) r := by
  simp only [profile,dite_eq_left i.isLt]

end Composition

section Recursion
variable {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (base : Definition f) (step : Definition g)

theorem base_mem_routes {r : List ℕ} (hr : r∈routes base) : 0::r∈routes (.recursion base step) := by
  have h : r∈rawRoutes base := by simpa only [routes,List.mem_dedup] using hr
  simp only [routes,List.mem_dedup,rawRoutes,List.mem_cons,List.mem_append]
  exact .inr (.inl (List.mem_map.mpr ⟨r,h,rfl⟩))

theorem step_mem_routes {r : List ℕ} (hr : r∈routes step) : 1::r∈routes (.recursion base step) := by
  have h : r∈rawRoutes step := by simpa only [routes,List.mem_dedup] using hr
  simp only [routes,List.mem_dedup,rawRoutes,List.mem_cons,List.mem_append]
  exact .inr (.inr (List.mem_map.mpr ⟨r,h,rfl⟩))

@[simp] theorem profile_base (r : List ℕ) : profile (.recursion base step) (0::r)=profile base r := rfl
@[simp] theorem profile_step (r : List ℕ) : profile (.recursion base step) (1::r)=profile step r := rfl

end Recursion

def symbolAt (offset : ℕ) (p r : List ℕ) : ℕ := functionAt offset (r.reverse++p)

@[simp] theorem symbolAt_root (o : ℕ) (p : List ℕ) : symbolAt o p []=functionAt o p := rfl

@[simp] theorem symbolAt_child (o : ℕ) (p r : List ℕ) (j : ℕ) :
    symbolAt o p (j::r)=symbolAt o (j::p) r := by simp [symbolAt,List.append_assoc]

theorem symbolAt_injective (o : ℕ) (p : List ℕ) : Function.Injective (symbolAt o p) := by
  intro a b h
  exact List.reverse_inj.mp (List.append_cancel_right (functionAt_injective o h))

theorem child_symbols_disjoint (o : ℕ) (p r s : List ℕ) {i j : ℕ} (h : i≠j) :
    symbolAt o (i::p) r≠symbolAt o (j::p) s := by
  rw [← symbolAt_child,← symbolAt_child]
  intro he
  exact h (List.cons.inj ((symbolAt_injective o p) he)).1

theorem symbolAt_fresh (o : ℕ) (p r : List ℕ) (i : ℕ) (hi : i<o) :
    symbolAt o p r≠functionLetter i := by
  intro he
  have hn := (indexedSymbol_increasing functionSymbol subscriptSymbol).injective he
  change o+Encodable.encode (r.reverse++p)=i at hn
  omega

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
