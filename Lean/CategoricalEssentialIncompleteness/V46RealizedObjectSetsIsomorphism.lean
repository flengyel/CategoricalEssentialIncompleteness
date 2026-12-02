/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RealizedObjectSetsCategory
public import Mathlib.CategoryTheory.Category.Cat

/-! # The object-term and set presentations of the arithmetic category

Section 6 identifies the functor sending a formal object term to its realized
set as an isomorphism of categories. Transport along an object equality leaves
the underlying program class fixed.
-/

@[expose] public section

open CategoryTheory FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.TypedProgramCategory FailureOfComposition.UniformIndexQuotient
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.RealizedObjectSets

namespace CategoricalEssentialIncompleteness.V46.RealizedObjectSets

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

private theorem term_transport {X Y : PrintedObjectCoding.NormalizedCategory T} (h : X = Y) :
    (eqToHom h).hom = (𝟙 _ : omegaObject T ⟶ omegaObject T) := by
  cases h
  rfl

private theorem set_transport {A B : SetPresentation T} (h : A = B) :
    (eqToHom h).hom = (𝟙 _ : omegaObject T ⟶ omegaObject T) := by
  cases h
  rfl

/-- Realization followed by the inverse choice of object term is the identity functor. -/
theorem realization_comp_term : realizationFunctor T ⋙ termFunctor T = 𝟭 _ :=
  (Functor.ext_of_iso (realizationEquivalence T).unitIso
    (fun X => (term_realization T X).symm)
    (fun X => InducedCategory.hom_ext ((term_transport T (term_realization T X).symm).symm))).symm

theorem term_comp_realization : termFunctor T ⋙ realizationFunctor T = 𝟭 _ :=
  Functor.ext_of_iso (realizationEquivalence T).counitIso (realization_term T)
    (fun A => InducedCategory.hom_ext ((set_transport T (realization_term T A)).symm))

end CategoricalEssentialIncompleteness.V46.RealizedObjectSets
