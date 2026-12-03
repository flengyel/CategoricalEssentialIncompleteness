/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingFixedNames

/-! # Equivalence under a change of name coding

The represented partial functions and their composition identify the categories
of uniform computations for the two codings used in §9.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open _root_.CategoricalEssentialIncompleteness.V46.Miller.Uniform
attribute [instance 2000] Uniform.nativeRestriction

def nameFamily (b : ℕ × ℕ ≃ ℕ) (a : Point) : Family :=
  ⟨{p | decodeName b p = a}, name_nonempty b a⟩

variable (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (a : Point)

def toForeign : RangeFunctor (PointObject a) (Object (nameFamily b a)) :=
  recodeRange (namePermutation_computable b hb) (fun p hp => (decodeName_canonical b p).trans hp)

def toStandard : RangeFunctor (Object (nameFamily b a)) (PointObject a) :=
  recodeRange (computable_inverse _ (namePermutation_computable b hb))
    (fun p hp => (decodeName_inverse b p).trans hp)

/-- One computable permutation of name bits, with its computable inverse,
gives mutually inverse functors on all formal objects and partial arrows. -/
def nameEquivalence : PointObject a ≌ Object (nameFamily b a) where
  functor := (toForeign b hb a).toFunctor
  inverse := (toStandard b hb a).toFunctor
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    simp only [Functor.id_map, Functor.comp_map, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact Arrow.ext rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    simp only [Functor.id_map, Functor.comp_map, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact Arrow.ext rfl)
  functor_unitIso_comp _ := by
    change 𝟙 _ ≫ 𝟙 _ = _
    simp

theorem equivalent_cuts :
    support ((toForeign b hb a).mapIdem (CutDigits.lowerIdem a)) = CutDigits.lowerCut a ∧
    support ((toForeign b hb a).mapIdem (CutDigits.upperIdem a)) = CutDigits.upperCut a :=
  ⟨CutDigits.lowerIdem_support a,CutDigits.upperIdem_support a⟩

/-- The source idempotents remain inseparable in the category built from the
fiber of the new decoding map. Transporting a possible complementary separator back
preserves the same partial identities and both bounding inequalities. -/
theorem equivalent_cut_inseparability
    (hi : Inseparable (CutDigits.lowerIdem a) (CutDigits.upperIdem a)) :
    Inseparable ((toForeign b hb a).mapIdem (CutDigits.lowerIdem a))
      ((toForeign b hb a).mapIdem (CutDigits.upperIdem a)) := by
  constructor
  · rw [← (toForeign b hb a).map_inf, hi.disjoint, (toForeign b hb a).map_bot]
  · rintro ⟨c,d,hc,hl,hr⟩
    apply hi.no_separator
    let G := toStandard b hb a
    refine ⟨G.mapIdem c,G.mapIdem d,G.map_complementary hc,?_,?_⟩
    · exact G.map_mono hl
    · exact G.map_mono hr

end CategoricalEssentialIncompleteness.V46.Miller.Coding
