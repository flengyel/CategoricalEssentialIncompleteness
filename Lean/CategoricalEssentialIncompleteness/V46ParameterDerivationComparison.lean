/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46CartesianRuleAlgebra

/-! # The canonical morphism from a derivation to its base change

The two projections record the original tree and the new conclusion.
On each ordered rule component the tree morphism preserves its constructor. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ArithmeticIndexedFibers.RuleBaseChange
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {F F' : D} {N : ℕ} {j : F' ⟶ F}
variable {R' : RulePresentation F' N} {R : RulePresentation F N}
variable (d : Data j R' R) (B' : Endofunctor.Algebra R'.inference) (hB' : IsInitial B')
variable (B : Endofunctor.Algebra R.inference)

abbrev Data.treeComparison : B' ⟶ d.translation.reindexAlgebra B := hB'.to _

def Data.treeMap : B'.a.left ⟶ B.a.left := d.translation.fold B' hB' B

@[reassoc] theorem Data.treeMap_conclusion : d.treeMap B' hB' B ≫ B.a.hom = B'.a.hom ≫ j :=
  d.translation.fold_conclusion B' hB' B

@[reassoc] theorem Data.treeComparison_fst :
    (d.treeComparison B' hB' B).f.left ≫ pullback.fst B.a.hom j = d.treeMap B' hB' B := rfl

@[reassoc] theorem Data.treeComparison_snd :
    (d.treeComparison B' hB' B).f.left ≫ pullback.snd B.a.hom j = B'.a.hom :=
  Over.w (d.treeComparison B' hB' B).f

@[reassoc] theorem Data.treeMap_constructor (i : Fin (N+1)) :
    Sigma.ι (R'.ruleObject B'.a) i ≫ B'.str.left ≫ d.treeMap B' hB' B =
      d.translation.mapRule (d.treeMap B' hB' B) (d.treeMap_conclusion B' hB' B) i ≫
        Sigma.ι (R.ruleObject B.a) i ≫ B.str.left := by
  have hh := congrArg (fun k => Sigma.ι (R'.ruleObject B'.a) i ≫ k) (d.translation.fold_constructor B' hB' B)
  simpa only [Data.treeMap,Sigma.ι_map_assoc] using hh

theorem Data.isIso_treeComparison (h : IsIso (d.treeComparison B' hB' B).f.left) :
    IsIso (d.treeComparison B' hB' B) := by
  let m := d.treeComparison B' hB' B
  have : IsIso ((Over.forget F').map m.f) := h
  have : IsIso m.f := isIso_of_reflects_iso m.f (Over.forget F')
  exact Endofunctor.Algebra.iso_of_iso m

/-- With an invertible tree comparison, the square of conclusion morphisms
is the pullback, including both projections. -/
theorem Data.treeSquare (h : IsIso (d.treeComparison B' hB' B)) :
    IsPullback (d.treeMap B' hB' B) B'.a.hom B.a.hom j := by
  let m := d.treeComparison B' hB' B
  let e := (Over.forget F').mapIso ((Endofunctor.Algebra.forget R'.inference).mapIso (asIso m))
  exact IsPullback.of_iso_pullback ⟨d.treeMap_conclusion B' hB' B⟩ e
    (d.treeComparison_fst B' hB' B) (d.treeComparison_snd B' hB' B)

def Data.initialOfTreeIso (h : IsIso (d.treeComparison B' hB' B)) :
    IsInitial (d.translation.reindexAlgebra B) := IsInitial.ofIso hB' (asIso (d.treeComparison B' hB' B))

end CategoricalEssentialIncompleteness.V46.ArithmeticIndexedFibers.RuleBaseChange
