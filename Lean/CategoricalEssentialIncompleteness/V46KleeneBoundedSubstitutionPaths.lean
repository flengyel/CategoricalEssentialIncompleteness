/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionPairs

/-! # A bounded formula for a path witnessing unequal Kleene expressions

One local test detects a discrepancy at the current pair. The other selects
corresponding proper operands of its two expressions. Two sets of binary
digits record the proper pairs on one path to a discrepancy.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution

def shortTest : 𝚺₀.Semisentence 4 := .mkSigma
  “S T a b. ∃ l<a+1, ∃ k<b+1, !logDef.val l a ∧ !logDef.val k b ∧
    (∀ i<S, i∈S → i≤l+k) ∧ (∀ j<T, j∈T → j<(l+k)+(l+k))”

def ruleTest (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6) : 𝚺₀.Semisentence 6 := .mkSigma
  “a b x t S T. !B.val a b x t ∨
    ∃ u<a, ∃ v<b, !D.val a b x t u v ∧ !markedTest.val u v S T”

def pathTest (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6) : 𝚺₀.Semisentence 4 :=
  let R := ruleTest B D
  .mkSigma “a b x t. ∃ S<(a*b+1)*(a*b+1)*2, ∃ T<(a*b+1)*(a*b+1)*2,
    !shortTest.val S T a b ∧ !R.val a b x t S T ∧
    ∀ u<S, ∀ v<S, !markedTest.val u v S T → !R.val u v x t S T”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance substitutionPathSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem all_marks_below (S : M) (P : M → Prop) :
    (∀ i<S, i∈S → P i) ↔ ∀ i∈S, P i :=
  ⟨fun h i hi => h i (lt_of_mem hi) hi,fun h i _ hi => h i hi⟩

@[simp] theorem short_eval (S T a b : M) :
    shortTest.val.Evalb ![S,T,a,b] ↔ short S T a b := by
  simp [shortTest,short,all_marks_below,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,log_le_self]

def limit (a b : M) : M := (a*b+1)*(a*b+1)*2

theorem limit_pos (a b : M) : 0 < limit a b := by
  unfold limit
  exact mul_pos (mul_pos (by simp) (by simp)) (by norm_num)

def pathRule (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6)
    (a b x t S T : M) : Prop :=
  B.val.Evalb ![a,b,x,t] ∨ ∃ u<a, ∃ v<b, D.val.Evalb ![a,b,x,t,u,v] ∧ marked S T u v

@[simp] theorem rule_eval (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6) (a b x t S T : M) :
    (ruleTest B D).val.Evalb ![a,b,x,t,S,T] ↔ pathRule B D a b x t S T := by
  simp [ruleTest,pathRule,Matrix.comp_vecCons'']

def closedPath (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6) (x t S T : M) : Prop :=
  ∀ u v : M, marked S T u v → pathRule B D u v x t S T

def path (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6) (a b x t : M) : Prop :=
  ∃ S<limit a b, ∃ T<limit a b, short S T a b ∧ pathRule B D a b x t S T ∧ closedPath B D x t S T

private theorem marked_bounds {S T u v : M} (h : marked S T u v) : u<S ∧ v<S := by
  have hs := lt_of_mem h.2.2.1
  exact ⟨(lt_add_of_pos_right u h.2.1).trans hs,(lt_add_of_pos_left v h.1).trans hs⟩

private theorem all_pairs_below (S T : M) (R : M → M → Prop) :
    (∀ u<S, ∀ v<S, marked S T u v → R u v) ↔ ∀ u v : M, marked S T u v → R u v :=
  ⟨fun h u v hm => h u (marked_bounds hm).1 v (marked_bounds hm).2 hm,
   fun h u _ v _ hm => h u v hm⟩

@[simp] theorem path_eval (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6) (a b x t : M) :
    (pathTest B D).val.Evalb ![a,b,x,t] ↔ path B D a b x t := by
  simp [pathTest,path,closedPath,limit,all_pairs_below,Matrix.comp_vecCons'']

theorem rule_mono (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6)
    {a b x t S T S' T' : M} (h : ∀ u v, marked S T u v → marked S' T' u v) :
    pathRule B D a b x t S T → pathRule B D a b x t S' T' := by
  rintro (hc | ⟨u,hu,v,hv,hd,hm⟩)
  · exact .inl hc
  · exact .inr ⟨u,hu,v,hv,hd,h u v hm⟩

theorem path_of_local {B : 𝚺₀.Semisentence 4} {D : 𝚺₀.Semisentence 6} {a b x t : M}
    (hc : B.val.Evalb ![a,b,x,t]) : path B D a b x t :=
  ⟨0,limit_pos _ _,0,limit_pos _ _,short_empty _ _,.inl hc,
    fun u v hm => (marked_empty u v hm).elim⟩

theorem path_of_operand {B : 𝚺₀.Semisentence 4} {D : 𝚺₀.Semisentence 6} {a b x t u v : M}
    (hu : u<a) (hv : v<b) (hpu : 0<u) (hpv : 0<v) (hul : u≤log a) (hvl : v≤log b)
    (hd : D.val.Evalb ![a,b,x,t,u,v]) (child : path B D u v x t) : path B D a b x t := by
  obtain ⟨S,_,T,_,hlen,root,hclosed⟩ := child
  let S' := insert (u+v) S
  let T' := insert ((u+v)+u) T
  have hits (c d : M) : marked S' T' c d ↔ (c=u ∧ d=v) ∨ marked S T c d :=
    marked_insert hpu hpv (intervals_below hlen).1 (intervals_below hlen).2 c d
  have keep (c d : M) : marked S T c d → marked S' T' c d := fun h => (hits c d).mpr (.inr h)
  have len : short S' T' a b := short_insert hlen hpv hul hvl
  have sizes := masks_bound len (hpu.trans hu) (hpv.trans hv)
  refine ⟨S',sizes.1,T',sizes.2,len,.inr ⟨u,hu,v,hv,hd,(hits u v).mpr (.inl ⟨rfl,rfl⟩)⟩,?_⟩
  intro c d hm
  rcases (hits c d).mp hm with ⟨rfl,rfl⟩ | old
  · exact rule_mono B D keep root
  · exact rule_mono B D keep (hclosed c d old)

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution
