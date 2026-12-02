/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46Inference
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Products

/-! # Fibers of ordered rule inputs at standard points

For a functor preserving finite limits and finite coproducts, a point in one
summand has a unique inverse image once its ordered children do. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u w
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteRulePointFibers

abbrev UniqueFiber {X Y : Type w} (f : X ⟶ Y) (y : Y) := ∃! x, f x = y

theorem pullbackFiber {X Y Z W : Type w} {t : X ⟶ Y} {l : X ⟶ Z} {r : Y ⟶ W} {b : Z ⟶ W}
    (s : IsPullback t l r b) (y : Y) (h : UniqueFiber b (r y)) : UniqueFiber t y := by
  obtain ⟨z,hz,hu⟩ := h
  obtain ⟨x,ht,hl⟩ := Types.exists_of_isPullback s y z hz.symm
  refine ⟨x,ht,fun x' hx => Types.ext_of_isPullback s (hx.trans ht.symm) ?_⟩
  rw [hl]
  apply hu
  have hw := ConcreteCategory.congr_hom s.w x'
  change r (t x') = b (l x') at hw
  rw [← hw,hx]

variable {D : Type u} [Category.{v} D] [Regular D] (K : D ⥤ Type w) [PreservesFiniteLimits K]

theorem terminalSubsingleton : Subsingleton (K.obj (⊤_ D)) := by
  let _ := Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj K _ terminalIsTerminal)
  infer_instance

theorem productFiber {X X' Y Y' : D} (f : X ⟶ Y) (f' : X' ⟶ Y') (p : K.obj (Y ⨯ Y'))
    (h : UniqueFiber (K.map f) (K.map prod.fst p))
    (h' : UniqueFiber (K.map f') (K.map prod.snd p)) : UniqueFiber (K.map (prod.map f f')) p := by
  obtain ⟨x,hx,ux⟩ := h
  obtain ⟨x',hx',ux'⟩ := h'
  let s := (IsPullback.of_hasBinaryProduct' X X').map K
  let t := (IsPullback.of_hasBinaryProduct' Y Y').map K
  have := terminalSubsingleton K
  obtain ⟨q,hq,hq'⟩ := Types.exists_of_isPullback s x x' (Subsingleton.elim _ _)
  have first (z : K.obj (X ⨯ X')) : K.map prod.fst (K.map (prod.map f f') z) = K.map f (K.map prod.fst z) := by
    rw [← Functor.map_comp_apply,prod.map_fst,Functor.map_comp_apply]
  have second (z : K.obj (X ⨯ X')) : K.map prod.snd (K.map (prod.map f f') z) = K.map f' (K.map prod.snd z) := by
    rw [← Functor.map_comp_apply,prod.map_snd,Functor.map_comp_apply]
  refine ⟨q,Types.ext_of_isPullback t (by rw [first,hq,hx]) (by rw [second,hq',hx']),?_⟩
  intro z hz
  apply Types.ext_of_isPullback s
  · exact (ux _ ((first z).symm.trans (congrArg (K.map prod.fst) hz))).trans hq.symm
  · exact (ux' _ ((second z).symm.trans (congrArg (K.map prod.snd) hz))).trans hq'.symm

omit [Regular D] [PreservesFiniteLimits K] in
theorem coproductFiber {ι : Type} [Finite ι] [HasFiniteCoproducts D] [PreservesFiniteCoproducts K]
    {X Y : ι → D} (f : ∀ i, X i ⟶ Y i) (i : ι) (y : K.obj (Y i))
    (h : UniqueFiber (K.map (f i)) y) :
    UniqueFiber (K.map (Limits.Sigma.map f)) (K.map (Sigma.ι Y i) y) := by
  let src := isColimitOfHasCoproductOfPreservesColimit K X
  let dst := isColimitOfHasCoproductOfPreservesColimit K Y
  have natural (j : ι) (x : K.obj (X j)) :
      K.map (Limits.Sigma.map f) (K.map (Sigma.ι X j) x) = K.map (Sigma.ι Y j) (K.map (f j) x) := by
    rw [← Functor.map_comp_apply,Sigma.ι_map,Functor.map_comp_apply]
  obtain ⟨x,hx,hu⟩ := h
  refine ⟨K.map (Sigma.ι X i) x,(natural i x).trans (congrArg (K.map (Sigma.ι Y i)) hx),?_⟩
  intro p hp
  obtain ⟨j,z,hz⟩ := Cofan.inj_jointly_surjective_of_isColimit src p
  change K.map (Sigma.ι X j) z = p at hz
  subst p
  change K.map (Limits.Sigma.map f) (K.map (Sigma.ι X j) z) = K.map (Sigma.ι Y i) y at hp
  rw [natural] at hp
  have hij := Cofan.eq_of_inj_apply_eq_of_isColimit dst (K.map (f j) z) y hp
  subst j
  exact congrArg (K.map (Sigma.ι X i)) (hu _ (Cofan.inj_injective_of_isColimit dst i hp))

end CategoricalEssentialIncompleteness.V46.FiniteRulePointFibers
