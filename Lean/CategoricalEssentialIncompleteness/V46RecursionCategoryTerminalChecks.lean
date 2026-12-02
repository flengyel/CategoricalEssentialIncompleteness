/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RecursionCategoryTerminal

/-! # The terminal-object consequence of Lemma 5.1 -/

@[expose] public section
universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RecursionCategory
open CategoricalEssentialIncompleteness.V46

example {R : Type u} [Category.{v} R] [PCategoryStruct R] [PCategory R]
    [HasZeroMorphisms R] [Prodominical R] [Isotype R] [PRecursionCategory R]
    {Z : RestrictionSubobjects.Tot R} (hZ : IsTerminal Z) {X Y : R} (f : X ⟶ Y) :
    f = 0 := morphism_eq_zero_of_total_terminal hZ f

#print axioms CategoricalEssentialIncompleteness.V46.morphism_eq_zero_of_total_terminal
