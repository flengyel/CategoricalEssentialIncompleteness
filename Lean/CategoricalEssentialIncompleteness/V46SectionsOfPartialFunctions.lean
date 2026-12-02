/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.PartialFunctions

/-! # Sections of partial functions

Section 2.2 describes a section by its domain and its choice of a preimage
at each point of the image. The restriction-category definition of a partial
monomorphism gives injectivity on its domain.
-/

@[expose] public section

open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.PartialFunctionSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable {X Y : Pfn.{u}}

/-- A section chooses exactly one preimage on the image and is undefined off the image. -/
theorem section_iff_preimages (p : X ⟶ Y) (s : Y ⟶ X) : SectionOf p s ↔
    (∀ y, (∃ x, x ∈ s y) ↔ ∃ x, y ∈ p x) ∧ (∀ y x, x ∈ s y → y ∈ p x) := by
  constructor
  · intro hs
    constructor
    · intro y
      have hd : rst s = (Ranges.range p).hom := congrArg Idem.hom hs.domain
      calc
        (∃ x, x ∈ s y) ↔ y ∈ rst s y := by simp only [mem_rst, and_true]
        _ ↔ y ∈ (Ranges.range p).hom y := by rw [hd]
        _ ↔ ∃ x, y ∈ p x := by simp only [mem_range, and_true]
    · intro y x hx
      have hy : y ∈ rst s y := (mem_rst s y y).mpr ⟨⟨x,hx⟩,rfl⟩
      rw [← hs.comp] at hy
      obtain ⟨w,hw,hwy⟩ := (mem_comp s p y y).mp hy
      rwa [Part.mem_unique hw hx] at hwy
  · rintro ⟨domain, preimage⟩
    have hcomp : s ≫ p = rst s := by
      apply PFun.ext
      intro y z
      simp only [mem_comp, mem_rst]
      constructor
      · rintro ⟨x, hx, hz⟩
        exact ⟨⟨x, hx⟩, Part.mem_unique hz (preimage _ _ hx)⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x, hx, preimage _ _ hx⟩
    refine ⟨hcomp, ?_⟩
    rw [hcomp]
    apply PFun.ext
    intro x y
    simp only [mem_comp, mem_rst, domain]
    constructor
    · rintro ⟨_, h, _, rfl⟩
      exact h
    · exact fun h => ⟨y, h, ⟨x, h⟩, rfl⟩

theorem partialMono_injective_on_domain (p : X ⟶ Y) (hp : PartialMono p) {x x' : X} {y : Y}
    (hx : y ∈ p x) (hx' : y ∈ p x') : x = x' := by
  let k (a : X) : X ⟶ X := fun _ => Part.some a
  have h : k x ≫ p = k x' ≫ p := by
    funext w
    change (Part.some x).bind p = (Part.some x').bind p
    rw [Part.bind_some, Part.bind_some, Part.eq_some_iff.mpr hx, Part.eq_some_iff.mpr hx']
  have found : x ∈ (k x ≫ rst p) x := (mem_comp _ _ _ _).mpr
    ⟨x, Part.mem_some_iff.mpr rfl, (mem_rst p x x).mpr ⟨⟨y,hx⟩, rfl⟩⟩
  rw [hp (k x) (k x') h] at found
  obtain ⟨t, ht, hxt⟩ := (mem_comp _ _ _ _).mp found
  exact ((mem_rst p t x).mp hxt).2.trans (Part.mem_some_iff.mp ht)

theorem section_mem_iff_of_partialMono (p : X ⟶ Y) (hp : PartialMono p) (s : Y ⟶ X) (hs : SectionOf p s)
    (x : X) (y : Y) : x ∈ s y ↔ y ∈ p x := by
  obtain ⟨domain, preimage⟩ := (section_iff_preimages p s).mp hs
  refine ⟨preimage y x, ?_⟩
  intro h
  obtain ⟨w, hw⟩ := (domain y).mpr ⟨x,h⟩
  rwa [partialMono_injective_on_domain p hp (preimage y w hw) h] at hw

/-- Sections of a partial monomorphism are equal as partial functions. -/
theorem section_unique_of_partialMono (p : X ⟶ Y) (hp : PartialMono p)
    {s t : Y ⟶ X} (hs : SectionOf p s) (ht : SectionOf p t) : s = t := by
  apply PFun.ext
  intro y x
  exact (section_mem_iff_of_partialMono p hp s hs x y).trans
    (section_mem_iff_of_partialMono p hp t ht x y).symm

/-- The section of a partial monomorphism is its inverse on its image. -/
theorem existsUnique_section_of_partialMono (p : X ⟶ Y) (hp : PartialMono p) :
    ∃! s : Y ⟶ X, SectionOf p s := by
  refine ⟨chosenSection p, chosenSection_isSection p, ?_⟩
  exact fun _ hs => section_unique_of_partialMono p hp hs (chosenSection_isSection p)

end CategoricalEssentialIncompleteness.V46.PartialFunctionSections
