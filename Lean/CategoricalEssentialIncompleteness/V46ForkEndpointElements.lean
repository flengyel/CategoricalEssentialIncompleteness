/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkFirstOrderApplication
public import Mathlib.CategoryTheory.Adjunction.Evaluation

/-! # Generalized elements at a fork component

Evaluation at a component of the fork in Proposition 10.8 has a left adjoint. Applied to
the terminal object, this adjoint represents numerical points at that component.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.EndpointElements
open NumericalTuples (Point)
open ForkDerivation.Diagram ForkFirstOrderErasure
abbrev C := NumericalTuples.Object
abbrev W (j : WalkingSpan) : Object :=
  (evaluationLeftAdjoint C j).obj NumericalTuples.terminalObject

/-- Generalized elements of W at j are precisely numerical points at j. -/
def points (j : WalkingSpan) (X : Object) : (W j ⟶ X) ≃ Point (X.obj j) :=
  ((evaluationAdjunctionRight C j).homEquiv NumericalTuples.terminalObject X).trans
    (NumericalUnderlying.pointHomEquiv (X.obj j)).symm

@[simp] theorem points_comp (j : WalkingSpan) {X Y : Object} (u : W j ⟶ X) (f : X ⟶ Y) :
    points j Y (u ≫ f) = (f.app j).toFun (points j X u) := by
  change (((evaluationAdjunctionRight C j).homEquiv _ _) (u ≫ f)).toFun _ = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

@[simp] theorem lift_comp (j : WalkingSpan) {X Y : Object} (u : Point (X.obj j)) (f : X ⟶ Y) :
    (points j X).symm u ≫ f = (points j Y).symm ((f.app j).toFun u) := by
  apply (points j Y).injective
  simp

theorem coprod_cases (j : WalkingSpan) {X Y : Object} (u : W j ⟶ X ⨿ Y) :
    (∃ a : W j ⟶ X, u = a ≫ coprod.inl) ∨ (∃ b : W j ⟶ Y, u = b ≫ coprod.inr) := by
  let G := (evaluation WalkingSpan C).obj j ⋙ NumericalUnderlying.functor
  have h := isColimitOfHasBinaryCoproductOfPreservesColimit G X Y
  have hc := (Types.binaryCofan_isColimit_iff _).mp ⟨h⟩
  have hz := (Set.eq_univ_iff_forall.mp hc.2.2.sup_eq_top) (points j _ u)
  rcases hz with ⟨a,ha⟩ | ⟨b,hb⟩
  · left
    refine ⟨(points j X).symm a, (points j _).injective ?_⟩
    rw [points_comp, Equiv.apply_symm_apply]
    exact ha.symm
  · right
    refine ⟨(points j Y).symm b, (points j _).injective ?_⟩
    rw [points_comp, Equiv.apply_symm_apply]
    exact hb.symm

theorem coprod_bijective (j : WalkingSpan) (X Y : Object) :
    Function.Bijective (Sum.elim (fun a : W j ⟶ X => a ≫ (coprod.inl : X ⟶ X ⨿ Y))
      (fun b : W j ⟶ Y => b ≫ coprod.inr)) := by
  let G := (evaluation WalkingSpan C).obj j ⋙ NumericalUnderlying.functor
  have h := isColimitOfHasBinaryCoproductOfPreservesColimit G X Y
  have hc := (Types.binaryCofan_isColimit_iff _).mp ⟨h⟩
  have disj (a : W j ⟶ X) (b : W j ⟶ Y)
      (he : a ≫ coprod.inl = b ≫ (coprod.inr : Y ⟶ X ⨿ Y)) : False := by
    have he' := congrArg (points j _) he
    rw [points_comp, points_comp] at he'
    exact Set.disjoint_left.mp hc.2.2.disjoint ⟨points j X a, rfl⟩ ⟨points j Y b, he'.symm⟩
  constructor
  · rintro (a | b) (a' | b') he
    · exact congrArg Sum.inl ((cancel_mono (coprod.inl : X ⟶ X ⨿ Y)).mp he)
    · exact (disj a b' he).elim
    · exact (disj a' b he.symm).elim
    · exact congrArg Sum.inr ((cancel_mono (coprod.inr : Y ⟶ X ⨿ Y)).mp he)
  · intro u
    rcases coprod_cases j u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr b, rfl⟩

theorem two_cases (j : WalkingSpan) (u : W j ⟶ Two (C := Object)) :
    u = Two.constant _ false ∨ u = Two.constant _ true := by
  rcases coprod_cases j u with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · left
    exact congrArg (fun f => f ≫ coprod.inl) (terminal.hom_ext _ _)
  · right
    exact congrArg (fun f => f ≫ coprod.inr) (terminal.hom_ext _ _)

abbrev num := ForkFirstOrderFormula.numbers
def numEquiv (j : WalkingSpan) : (W j ⟶ num) ≃ ℕ :=
  (points j num).trans (Equiv.Set.univ ℕ)
def name (j : WalkingSpan) (n : ℕ) : W j ⟶ num := (numEquiv j).symm n

theorem name_bijective (j : WalkingSpan) : Function.Bijective (name j) :=
  (numEquiv j).symm.bijective

theorem name_test (j : WalkingSpan) (x y : ℕ) :
    prod.lift (name j x) (name j y) ≫ firstOrder.decidableVariables.test =
      Two.constant _ (x == y) := by
  by_cases h : x = y
  · subst y
    simpa using (firstOrder.decidableVariables.test_true_iff (name j x) (name j x)).mpr rfl
  · have hxy : name j x ≠ name j y := fun he => h ((numEquiv j).symm.injective he)
    rcases two_cases j (prod.lift (name j x) (name j y) ≫ firstOrder.decidableVariables.test)
      with hf | ht
    · rwa [show (x == y) = false from beq_eq_false_iff_ne.mpr h]
    · exact (hxy ((firstOrder.decidableVariables.test_true_iff _ _).mp ht)).elim

end CategoricalEssentialIncompleteness.V46.EndpointElements
