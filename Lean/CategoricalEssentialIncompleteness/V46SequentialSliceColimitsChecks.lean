module

import CategoricalEssentialIncompleteness.V46SequentialSliceColimits

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SequentialSliceColimits

universe u v
variable (C : Type u) [Category.{v} C] [HasFiniteLimits C] [HasColimitsOfShape ℕ C]
  [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)]

example (P : C) : PreservesFiniteLimits (colim : (ℕ ⥤ Over P) ⥤ Over P) :=
  sliceColimPreservesFiniteLimits C P

example {P Q : C} (u : Q ⟶ P) : PreservesColimitsOfShape ℕ (Over.pullback u) :=
  pullbackPreservesSequential C u

attribute [local instance] sliceHasFiniteLimits

example (P : C) (J : Type) [SmallCategory J] [FinCategory J] :
    PreservesColimitsOfShape ℕ (lim : (J ⥤ Over P) ⥤ Over P) := by
  let := sliceColimPreservesFiniteLimits C P
  exact limPreservesSequential (Over P) J

#print axioms limPreservesSequential
#print axioms sliceColimPreservesFiniteLimits
#print axioms pullbackPreservesSequential
