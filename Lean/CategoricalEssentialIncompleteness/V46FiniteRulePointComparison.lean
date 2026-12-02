/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46FiniteRulePointFibers
public import CategoricalEssentialIncompleteness.V46FiniteRuleRanks
public import Mathlib.Tactic.FinCases

/-! # Unique lifting of finite derivation trees

A morphism between two algebras with invertible structure lifts every tree
uniquely when its target has a natural-number rank decreasing on each child. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u w
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteRulePointFibers
open FiniteRuleRanks (constructor children)
variable {D : Type u} [Category.{v} D] [Regular D] [HasFiniteCoproducts D]
variable (K : D ⥤ Type w) [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable {F : D} (R : RulePresentation F 2)
variable (A B : Endofunctor.Algebra R.inference) (m : A ⟶ B)

def structureIso (h : IsIso A.str) : K.obj (∐ (R.ruleObject A.a)) ≅ K.obj A.a.left :=
  K.mapIso ((Over.forget F).mapIso (asIso A.str))

private theorem transportFiber {X X' Y Y' : Type w} (a : X ≅ X') (b : Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') (hw : ∀ x, g (a.hom x) = b.hom (f x)) (y : Y)
    (h : UniqueFiber f y) : UniqueFiber g (b.hom y) := by
  obtain ⟨x,hx,hu⟩ := h
  refine ⟨a.hom x,(hw x).trans (congrArg b.hom hx),?_⟩
  intro z hz
  obtain ⟨z,rfl⟩ := a.toEquiv.surjective z
  apply congrArg a.hom
  apply hu
  exact b.toEquiv.injective ((hw z).symm.trans hz)

theorem constructorFiber (a : IsIso A.str) (b : IsIso B.str)
    (i : Fin 3) (r : K.obj (R.ruleObject B.a i))
    (input : UniqueFiber (K.map (finitePowerMap m.f.left i.val)) (K.map (children R B i) r)) :
    UniqueFiber (K.map m.f.left) (K.map (constructor R B i) r) := by
  have hr := pullbackFiber ((R.ruleMap_isPullback m.f i).map K) r input
  have hs := coproductFiber K (R.ruleMap m.f) i r hr
  have natural := congrArg Over.Hom.left m.h
  change Limits.Sigma.map (R.ruleMap m.f) ≫ B.str.left = A.str.left ≫ m.f.left at natural
  rw [constructor,Functor.map_comp_apply]
  apply transportFiber (structureIso K R A a) (structureIso K R B b) _ _ _ _ hs
  intro x
  change K.map m.f.left (K.map A.str.left x) = K.map B.str.left (K.map (Limits.Sigma.map _) x)
  rw [← Functor.map_comp_apply,← natural,Functor.map_comp_apply]
  rfl

omit [PreservesFiniteLimits K] in
theorem constructor_cases (b : IsIso B.str) (y : K.obj B.a.left) :
    ∃ (i : Fin 3) (r : K.obj (R.ruleObject B.a i)), K.map (constructor R B i) r = y := by
  let e := (structureIso K R B b).toEquiv
  obtain ⟨i,r,hr⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (isColimitOfHasCoproductOfPreservesColimit K (R.ruleObject B.a)) (e.symm y)
  change K.map (Sigma.ι (R.ruleObject B.a) i) r = e.symm y at hr
  refine ⟨i,r,?_⟩
  rw [constructor,Functor.map_comp_apply,hr]
  exact e.apply_symm_apply y

structure Decreasing (rank : K.obj B.a.left → ℕ) : Prop where
  unary : ∀ r : K.obj (R.ruleObject B.a 1),
    rank (K.map (children R B 1) r) < rank (K.map (constructor R B 1) r)
  binary_left : ∀ r : K.obj (R.ruleObject B.a 2),
    rank (K.map (children R B 2 ≫ prod.fst) r) < rank (K.map (constructor R B 2) r)
  binary_right : ∀ r : K.obj (R.ruleObject B.a 2),
    rank (K.map (children R B 2 ≫ prod.snd) r) < rank (K.map (constructor R B 2) r)

theorem bijective (a : IsIso A.str) (b : IsIso B.str) (rank : K.obj B.a.left → ℕ)
    (h : Decreasing K R B rank) : Function.Bijective (K.map m.f.left) := by
  have aux : ∀ n,∀ y : K.obj B.a.left, rank y = n → UniqueFiber (K.map m.f.left) y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy
      obtain ⟨i,r,rfl⟩ := constructor_cases K R B b y
      apply constructorFiber K R A B m a b i r
      fin_cases i
      · let p : K.obj (⊤_ D) := K.map (children R B 0) r
        change UniqueFiber (K.map (𝟙 (⊤_ D))) p
        rw [CategoryTheory.Functor.map_id]
        exact ⟨p,rfl,fun _ he => he⟩
      · exact ih _ (hy ▸ h.unary r) _ rfl
      · apply productFiber K
        · apply ih _ (hy ▸ h.binary_left r)
          rw [Functor.map_comp_apply]
          rfl
        · apply ih _ (hy ▸ h.binary_right r)
          rw [Functor.map_comp_apply]
          rfl
  constructor
  · intro x y he
    obtain ⟨_,_,hu⟩ := aux _ (K.map m.f.left y) rfl
    exact (hu x he).trans (hu y rfl).symm
  · intro y
    exact (aux _ y rfl).exists

end CategoricalEssentialIncompleteness.V46.FiniteRulePointFibers
