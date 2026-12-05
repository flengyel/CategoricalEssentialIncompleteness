/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ClosedSubobjectInclusions

/-! # Applications of inclusions between rule-closed subobjects -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
universe v u
namespace CategoricalEssentialIncompleteness.V46

variable {D : Type u} [Category.{v} D]

example {F : D} (H : Over F ⥤ Over F) {T U : Over F}
    [Mono U.hom] (α : H.obj T ⟶ T) (β : H.obj U ⟶ U) (h : T ⟶ U) :
    α ≫ h = H.map h ≫ β :=
  closed_inclusion_commutes (H := H) (α := α) (β := β) (h := h)

end CategoricalEssentialIncompleteness.V46

open CategoricalEssentialIncompleteness.V46
#print axioms closed_inclusion_commutes
