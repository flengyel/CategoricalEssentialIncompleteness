/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import CategoricalEssentialIncompleteness.V46MonicPartialMapEquivalence

/-! # Empty spans in the total category

The empty span of §4.6 absorbs composition on both sides. Pulling the
initial object back along either leg again gives an initial object.
-/

@[expose] public section
noncomputable section

universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46

namespace PartialMaps
variable {D : Type u} [Category.{v} D] [HasPullbacks D] [HasInitial D] [HasStrictInitialObjects D]

def emptySpan (X Y : Par D) : Raw X Y :=
  ⟨⊥_ D, initial.to X.obj, initial.to Y.obj, ⟨fun f g _ => initial.strict_hom_ext f g⟩, by trivial⟩

/-- Any span whose apex maps into the strict initial object represents zero. -/
theorem ofSpan_eq_empty {X Y : Par D} (s : Raw X Y) (k : s.apex ⟶ ⊥_ D) :
    ofSpan s = ofSpan (emptySpan X Y) := by
  let e := asIso k
  have h := initialIsInitial.ofIso e.symm
  exact ofSpan_eq_of_iso (CategoryTheory.Span.mkIso e (h.hom_ext _ _) (h.hom_ext _ _))

instance : HasZeroMorphisms (Par D) where
  zero X Y := ⟨ofSpan (emptySpan X Y)⟩
  comp_zero {X Y} f Z := by
    induction f using Quotient.inductionOn with | _ s =>
      exact ofSpan_eq_empty (s ≫ emptySpan Y Z) (pullback.snd _ _)
  zero_comp X {Y Z} f := by
    induction f using Quotient.inductionOn with | _ s =>
      exact ofSpan_eq_empty (emptySpan X Y ≫ s) (pullback.fst _ _)

instance : RestrictionZero (Par D) where
  restrict_zero _ _ := rfl

end PartialMaps

namespace RestrictionSubobjects
variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Splits C]
  [HasPullbacks (Tot C)] [FinitaryExtensive (Tot C)] (inverses : MonoInverses C)

/-- The span representation transports the empty spans to zero morphisms. -/
@[instance_reducible] def zerosOfMonoInverses : HasZeroMorphisms C :=
  (MonicPartialMapEquivalence.selfEquivalence inverses).fullyFaithfulInverse.hasZeroMorphisms

/-- The transported zeros have empty restriction domains. -/
theorem restrictionZeroOfMonoInverses :
    letI := zerosOfMonoInverses inverses
    RestrictionZero C := by
  let _ := zerosOfMonoInverses inverses
  let E := MonicPartialMapEquivalence.selfEquivalence inverses
  constructor
  intro X Y
  apply E.inverse.map_injective
  calc
    E.inverse.map (rst (0 : X ⟶ Y)) = rst (E.inverse.map (0 : X ⟶ Y)) :=
      MonicPartialMapEquivalence.inverse_preserves_restrictions inverses
        (CategoryTheory.Equivalence.refl (C := Tot C)) _
    _ = E.inverse.map (0 : X ⟶ X) := by simp only [Functor.map_zero, RestrictionZero.restrict_zero]

end RestrictionSubobjects
end CategoricalEssentialIncompleteness.V46
