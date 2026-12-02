/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.PartialFunctionFamilies

/-! # Singleton families and partial monomorphisms

The proof of Theorem D.1 tests a partial monomorphism using two total
morphisms from a family supported at one coordinate. The inverse on the
image of each component has its converse graph.
-/

@[expose] public section

universe u w

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.RestrictionCategory

namespace CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctionFamilies

variable {I : Type w} {X Y : Family.{u} I}

/-- A singleton at `i` and the empty set at every other coordinate. -/
def singletonFamily (i : I) : Family.{u} I :=
  fun j => PartialFun.of (ULift.{u} (PLift (j = i)))

def singletonPoint (i : I) : (singletonFamily.{u} i) i := ⟨⟨rfl⟩⟩

theorem singleton_point_unique (i : I) (q : (singletonFamily.{u} i) i) :
    q = singletonPoint i := by
  rcases q with ⟨⟨h⟩⟩
  rfl

theorem singleton_empty_at_other {i j : I} (h : j ≠ i) : IsEmpty ((singletonFamily.{u} i) j) :=
  ⟨fun q => h q.down.down⟩

/-- The total family morphism selecting `x` at the single inhabited component. -/
def selectPoint (i : I) (x : X i) : singletonFamily i ⟶ X :=
  fun _ q => Part.some (cast (congrArg (fun k : I => ↥(X k)) q.down.down.symm) x)

theorem selectPoint_total (i : I) (x : X i) : isTotal (selectPoint i x) := by
  funext j
  apply PFun.ext
  intro q r
  change r ∈ PartialFunctions.restriction (selectPoint i x j) q ↔ r ∈ Part.some q
  rw [PartialFunctions.mem_restriction, Part.mem_some_iff]
  exact ⟨And.right, fun h => ⟨⟨_, Part.mem_some _⟩, h⟩⟩

/-- A partial monomorphism of families is injective on each coordinate domain. -/
theorem equal_of_partialMono_coordinate (p : X ⟶ Y) (hp : PartialMono p)
    (i : I) {x x' : X i} {y : Y i} (hx : y ∈ p i x) (hx' : y ∈ p i x') : x = x' := by
  have he : selectPoint i x ≫ p = selectPoint i x' ≫ p := by
    funext j q
    rcases q with ⟨⟨h⟩⟩
    cases h
    change (Part.some x).bind (p _) = (Part.some x').bind (p _)
    simpa only [Part.bind_some] using
      (Part.eq_some_iff.mpr hx).trans (Part.eq_some_iff.mpr hx').symm
  have eq := congrFun (congrFun (hp _ _ he) i) (singletonPoint i)
  change (Part.some x).bind (PartialFunctions.restriction (p i)) =
    (Part.some x').bind (PartialFunctions.restriction (p i)) at eq
  simp only [Part.bind_some] at eq
  have mem : x ∈ PartialFunctions.restriction (p i) x :=
    (PartialFunctions.mem_restriction _ _ _).mpr ⟨⟨y, hx⟩, rfl⟩
  rw [eq] at mem
  exact ((PartialFunctions.mem_restriction _ _ _).mp mem).2

/-- On the image of a coordinate, the chosen section returns the unique preimage. -/
theorem coordinate_section_graph (p : X ⟶ Y) (hp : PartialMono p)
    (i : I) (x : X i) (y : Y i) :
    x ∈ PartialFunctions.chosenSection (p i) y ↔ y ∈ p i x := by
  constructor
  · exact PartialFunctions.chosenSection_sound (p i) y x
  · intro h
    obtain ⟨x', hx'⟩ := (PartialFunctions.chosenSection_domain (p i) y).mpr ⟨x, h⟩
    have eq := equal_of_partialMono_coordinate p hp i
      (PartialFunctions.chosenSection_sound (p i) y x' hx') h
    exact eq ▸ hx'

/-- The inverses on the coordinate images assemble to a section of the family. -/
theorem section_of_coordinate_inverses (p : X ⟶ Y) (hp : PartialMono p) :
    ∃ s : Y ⟶ X, SectionOf p s ∧ ∀ (i : I) (x : X i) (y : Y i),
      x ∈ s i y ↔ y ∈ p i x :=
  ⟨fun i => PartialFunctions.chosenSection (p i),
    ⟨funext fun i => (PartialFunctions.chosenSection_isSection (p i)).comp,
      funext fun i => (PartialFunctions.chosenSection_isSection (p i)).receives⟩,
    coordinate_section_graph p hp⟩

end CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctionFamilies
