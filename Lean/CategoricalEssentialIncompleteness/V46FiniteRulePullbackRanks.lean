/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46CartesianRuleAlgebra
public import CategoricalEssentialIncompleteness.V46FiniteRulePointComparison

/-! # The size of a proof after change of parameter

The size of a pulled-back derivation is the size of its projection.
At every constructor the projection retains the ordered children. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u w
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteRuleRanks
open ArithmeticIndexedFibers.RuleBaseChange FiniteRulePointFibers
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {F F' : D} {j : F' ⟶ F} {R' : RulePresentation F' 2} {R : RulePresentation F 2}
variable (d : Data j R' R) (B : Endofunctor.Algebra R.inference)
local notation "A" => d.translation.reindexAlgebra B
local notation "π" => pullback.fst B.a.hom j

@[reassoc] theorem projection_constructor (i : Fin 3) :
    constructor R' A i ≫ π = d.translation.mapRule π pullback.condition i ≫ constructor R B i := by
  unfold constructor
  erw [Category.assoc,d.translation.reindexAlgebra_str_fst B,Sigma.ι_map_assoc]
  rfl

variable (O : Operations D) (hB : IsInitial B)
def pulledSize : (A).a.left ⟶ O.carrier := π ≫ size O R B hB

theorem pulled_unary_size :
    constructor R' A 1 ≫ pulledSize d B O hB = children R' A 1 ≫ pulledSize d B O hB ≫ O.unary := by
  unfold pulledSize
  rw [← Category.assoc,projection_constructor,Category.assoc,unary_size]
  unfold children
  erw [← Category.assoc,d.translation.mapRule_snd,Category.assoc]
  simp only [finitePowerMap,Category.assoc]

theorem pulled_binary_size :
    constructor R' A 2 ≫ pulledSize d B O hB =
      children R' A 2 ≫ prod.map (pulledSize d B O hB) (pulledSize d B O hB) ≫ O.binary := by
  unfold pulledSize
  rw [← Category.assoc,projection_constructor,Category.assoc,binary_size]
  unfold children
  erw [← Category.assoc,d.translation.mapRule_snd,Category.assoc]
  simp only [finitePowerMap,prod.map_map_assoc]

variable (K : D ⥤ Type w) (v : Interpretation O K)
def rank (x : K.obj (A).a.left) := v.value (K.map (pulledSize d B O hB) x)

theorem decreasing : Decreasing K R' A (rank d B O hB K v) where
  unary r := by
    let n := pulledSize d B O hB
    have hw := congrArg (fun m => K.map m r) (pulled_unary_size d B O hB)
    simp only [Functor.map_comp_apply] at hw
    exact (v.unary_lt (K.map n (K.map (children R' A 1) r))).trans_eq (congrArg v.value hw.symm)
  binary_left r := by
    let n := pulledSize d B O hB
    let z := K.map (prod.map n n) (K.map (children R' A 2) r)
    have e : (children R' A 2 ≫ prod.fst) ≫ n = (children R' A 2 ≫ prod.map n n) ≫ prod.fst := by simp
    have he := congrArg (fun m => K.map m r) e
    have hw := congrArg (fun m => K.map m r) (pulled_binary_size d B O hB)
    simp only [Functor.map_comp_apply] at he hw
    convert! (congrArg v.value he).trans_lt ((v.binary_left_lt z).trans_eq (congrArg v.value hw.symm)) using 1
    simp only [rank,n,Functor.map_comp_apply]
    rfl
  binary_right r := by
    let n := pulledSize d B O hB
    let z := K.map (prod.map n n) (K.map (children R' A 2) r)
    have e : (children R' A 2 ≫ prod.snd) ≫ n = (children R' A 2 ≫ prod.map n n) ≫ prod.snd := by simp
    have he := congrArg (fun m => K.map m r) e
    have hw := congrArg (fun m => K.map m r) (pulled_binary_size d B O hB)
    simp only [Functor.map_comp_apply] at he hw
    convert! (congrArg v.value he).trans_lt ((v.binary_right_lt z).trans_eq (congrArg v.value hw.symm)) using 1
    simp only [rank,n,Functor.map_comp_apply]

variable [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
include hB v in
theorem comparison_bijective (B' : Endofunctor.Algebra R'.inference) (hB' : IsInitial B') :
    Function.Bijective (K.map (hB'.to A).f.left) := by
  have := Endofunctor.Algebra.Initial.str_isIso hB
  exact bijective K R' B' A _ (Endofunctor.Algebra.Initial.str_isIso hB') (d.reindex_structure_isIso B)
    _ (decreasing d B O hB K v)

end CategoricalEssentialIncompleteness.V46.FiniteRuleRanks
