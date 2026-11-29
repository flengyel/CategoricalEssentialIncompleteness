module

import CategoricalEssentialIncompleteness.V46SequentialInitialAlgebra

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SequentialInitialAlgebra

noncomputable section

universe v u v' u'
variable {C : Type u} [Category.{v} C] (H : C ⥤ C) {Z : C} (z : IsInitial Z)
  (c : Cocone (chain H z)) (hc : IsColimit c) [PreservesColimit (chain H z) H]

example : IsInitial (algebra H z c hc) := isInitial H z c hc

example {D : Type u'} [Category.{v'} D] (K : D ⥤ D) (U : C ⥤ D)
    (e : U ⋙ K ≅ H ⋙ U) (uz : IsInitial (U.obj Z))
    [PreservesColimit (chain H z) U] [PreservesColimit (chain K uz) K] :
    IsInitial (mapAlgebra H K U e (algebra H z c hc)) :=
  reindexedIsInitial H z c hc K U e uz

example [HasInitial C] [HasColimitsOfShape ℕ C] [PreservesColimitsOfShape ℕ H] :
    Σ A : Endofunctor.Algebra H, IsInitial A := initialAlgebra H

#print axioms initialAlgebra
#print axioms isInitial
#print axioms reindexedIsInitial
