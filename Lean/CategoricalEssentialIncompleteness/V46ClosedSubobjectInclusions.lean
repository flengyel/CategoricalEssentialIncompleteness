/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46Inference

/-! # Inclusions of closed rule algebras in Appendix A -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

universe v u
namespace CategoricalEssentialIncompleteness.V46

variable {D : Type u} [Category.{v} D]

/-- The two composites have the same conclusion over the formula object F. -/
theorem closed_inclusion_commutes {F : D} (H : Over F ⥤ Over F) {T U : Over F}
    [Mono U.hom] (α : H.obj T ⟶ T) (β : H.obj U ⟶ U) (h : T ⟶ U) :
    α ≫ h = H.map h ≫ β := by
  apply Over.OverMorphism.ext
  apply (cancel_mono U.hom).mp
  exact (Over.w (α ≫ h)).trans (Over.w (H.map h ≫ β)).symm

end CategoricalEssentialIncompleteness.V46
