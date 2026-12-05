/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.PartialFunctions

/-! # Sections and converse graphs of partial functions -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.RestrictionCategory

namespace CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

universe u

/-- A partial function is a section precisely when it selects preimages on
the image of the original function and is undefined elsewhere. -/
theorem section_iff_selects_preimages {X Y : Pfn.{u}} (p : X ⟶ Y) (s : Y ⟶ X) :
    SectionOf p s ↔ (∀ (y : Y) (x : X), x ∈ s y → y ∈ p x) ∧
      (∀ y : Y, (∃ x : X, x ∈ s y) ↔ ∃ x : X, y ∈ p x) := by
  constructor
  · intro hs
    have equal_domains := congrArg Idem.hom hs.domain
    refine ⟨?_, fun y => ?_⟩
    · intro y x hx
      have hh : y ∈ rst s y := (mem_rst s y y).mpr ⟨⟨x, hx⟩, rfl⟩
      rw [← hs.comp] at hh
      obtain ⟨z, hz, hy⟩ := (mem_comp s p y y).mp hh
      exact Part.mem_unique hz hx ▸ hy
    · have same : y ∈ rst s y ↔ y ∈ (Ranges.range p).hom y := by
        change y ∈ (Idem.ofRestrict s).hom y ↔ _
        rw [equal_domains]
      simpa only [mem_rst, mem_range, and_true] using same
  · rintro ⟨sound, domain⟩
    have right : s ≫ p = rst s := by
      apply PFun.ext
      intro y z
      rw [mem_comp, mem_rst]
      constructor
      · rintro ⟨x, hx, hz⟩
        exact ⟨⟨x, hx⟩, Part.mem_unique hz (sound y x hx)⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x, hx, sound _ x hx⟩
    refine ⟨right, ?_⟩
    rw [right]
    apply PFun.ext
    intro x y
    rw [mem_comp]
    constructor
    · rintro ⟨z, hz, hy⟩
      exact ((mem_rst s z y).mp hy).2.symm ▸ hz
    · intro hy
      exact ⟨y, hy, (mem_rst s y y).mpr ⟨(domain y).mpr ⟨x, hy⟩, rfl⟩⟩

/-- Two points with the same image are separated by the restriction of a
partial monomorphism, as tested by constant maps from a singleton. -/
theorem equal_inputs_of_partialMono {X Y : Pfn.{u}} (p : X ⟶ Y) (hp : PartialMono p)
    {x x' : X} {y : Y} (hx : y ∈ p x) (hx' : y ∈ p x') : x = x' := by
  let singleton : Pfn.{u} := PUnit
  let point (a : X) : singleton ⟶ X := fun _ => Part.some a
  have equal_outputs : point x ≫ p = point x' ≫ p := by
    funext q
    change (Part.some x).bind p = (Part.some x').bind p
    simpa only [Part.bind_some] using
      (Part.eq_some_iff.mpr hx).trans (Part.eq_some_iff.mpr hx').symm
  have equal_domains := congrFun (hp _ _ equal_outputs) PUnit.unit
  change (Part.some x).bind (rst p) = (Part.some x').bind (rst p) at equal_domains
  simp only [Part.bind_some] at equal_domains
  have on_domain := (mem_rst p x x).mpr ⟨⟨y, hx⟩, rfl⟩
  rw [equal_domains] at on_domain
  exact ((mem_rst p x' x).mp on_domain).2

/-- The converse graph is the unique section of a partial monomorphism. -/
theorem inverse_graph_of_partialMono {X Y : Pfn.{u}} (p : X ⟶ Y) (hp : PartialMono p) :
    (∀ (x : X) (y : Y), x ∈ chosenSection p y ↔ y ∈ p x) ∧
      ∀ s : Y ⟶ X, SectionOf p s → chosenSection p = s := by
  refine ⟨fun x y => ⟨chosenSection_sound p y x, ?_⟩,
    fun s hs => hp.section_unique (chosenSection_isSection p) hs⟩
  intro hx
  obtain ⟨z, hz⟩ := (chosenSection_domain p y).mpr ⟨x, hx⟩
  have hzx := equal_inputs_of_partialMono p hp (chosenSection_sound p y z hz) hx
  exact hzx ▸ hz

end CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions
