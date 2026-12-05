/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalConditionals
public import CategoricalEssentialIncompleteness.V46ArithmeticSetModelLaws
public import CategoricalEssentialIncompleteness.RecursivePairs

/-! # Computably enumerable domains on each formal numerical type -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.NumericalConditionals
open ClassicalPrograms

def codingIso (W : Rec) : W ≅ U := Q.mapIso (PrintedObjectCoding.isoToOmega 𝗣𝗔 (objectCode W.base))

theorem codingIso_value (W : Rec) (x : J.obj W) : J.map (codingIso W).hom x = Part.some (code W x) :=
  Part.eq_some_iff.mpr ((ArithmeticDiagonalCodes.mem_model_relation ℕ
    (PrintedObjectCoding.isoToOmega 𝗣𝗔 (objectCode W.base)).hom x (code W x)).mpr
    (PrintedObjectCoding.value_model 𝗣𝗔 ℕ (objectCode W.base) x))

def ofCodedDomain (W : Rec) (D : Set ℕ) (hD : REPred (· ∈ D)) : Idem W :=
  Idem.pull (codingIso W).hom (supportIdem D hD)

theorem codedDomain_ofCodedDomain (W : Rec) (D : Set ℕ) (hD : REPred (· ∈ D)) :
    codedDomain (ofCodedDomain W D hD) = D := by
  ext n
  obtain ⟨x, rfl⟩ := (PrintedObjectCoding.value_bijective 𝗣𝗔 ℕ (objectCode W.base)).2 n
  rw [mem_codedDomain, ofCodedDomain, RangeFunctor.map_pull, supportIdem_image, support_pull, support_setIdem]
  change (∃ y ∈ J.map (codingIso W).hom x, y ∈ D) ↔ _
  rw [codingIso_value]
  simp

theorem le_iff_support_subset {W : Rec} (a b : Idem W) :
    a ≤ b ↔ support (inclusionRangeFunctor.mapIdem a) ⊆ support (inclusionRangeFunctor.mapIdem b) := by
  refine ⟨fun h => (le_iff_support _ _).mp (inclusionRangeFunctor.map_mono h), fun h => ?_⟩
  have h' := (le_iff_support _ _).mpr h
  apply Idem.le_def.mpr
  apply J.map_injective
  rw [Functor.map_comp]
  exact Idem.le_def.mp h'

theorem codedDomain_le {W : Rec} (a b : Idem W) : a ≤ b ↔ codedDomain a ⊆ codedDomain b := by
  rw [le_iff_support_subset]
  refine ⟨Set.image_mono, fun h x hx => (mem_codedDomain b x).mp (h ((mem_codedDomain a x).mpr hx))⟩

def codedDomainOrderIso (W : Rec) : Idem W ≃o {D : Set ℕ // REPred (· ∈ D)} where
  toFun a := ⟨codedDomain a, codedDomain_enumerable a⟩
  invFun D := ofCodedDomain W D.val D.property
  left_inv a := by
    apply le_antisymm
    · exact (codedDomain_le _ a).mpr (codedDomain_ofCodedDomain W _ _).le
    · exact (codedDomain_le a _).mpr (codedDomain_ofCodedDomain W _ _).symm.le
  right_inv D := Subtype.ext (codedDomain_ofCodedDomain W D.val D.property)
  map_rel_iff' := (codedDomain_le _ _).symm

private theorem eq_of_support_eq {W : Rec} {a b : Idem W}
    (eq : support (inclusionRangeFunctor.mapIdem a) = support (inclusionRangeFunctor.mapIdem b)) :
    a = b := by
  apply le_antisymm
  · exact (le_iff_support_subset a b).mpr eq.le
  · exact (le_iff_support_subset b a).mpr eq.symm.le

theorem complemented_iff_recursive {W : Rec} (a : Idem W) :
    (∃ b, Complementary a b) ↔ ComputablePred (· ∈ codedDomain a) := by
  refine ⟨fun ⟨_, hc⟩ => codedDomain_decidable hc, fun ha => ?_⟩
  let b := ofCodedDomain W (codedDomain a)ᶜ ha.not.to_re
  have hb (x : J.obj W) : x ∈ support (inclusionRangeFunctor.mapIdem b) ↔
      x ∉ support (inclusionRangeFunctor.mapIdem a) := by
    rw [← mem_codedDomain b, ← mem_codedDomain a]
    rw [show codedDomain b = _ from codedDomain_ofCodedDomain W _ _]
    rfl
  refine ⟨b, ?_, ?_⟩
  · apply eq_of_support_eq
    rw [RangeFunctor.map_inf, RangeFunctor.map_bot, support_inf, support_bot]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x h => (hb x).mp h.2 h.1
  · apply eq_of_support_eq
    rw [RangeFunctor.map_sup, RangeFunctor.map_top, support_sup, support_top]
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ support (inclusionRangeFunctor.mapIdem a)
    · exact Or.inl h
    · exact Or.inr ((hb x).mpr h)

theorem support_of_set (W : Rec) (D : Set (J.obj W)) (hD : REPred (· ∈ code W '' D)) :
    support (inclusionRangeFunctor.mapIdem (ofCodedDomain W (code W '' D) hD)) = D := by
  ext x
  rw [← mem_codedDomain, codedDomain_ofCodedDomain]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (PrintedObjectCoding.value_bijective 𝗣𝗔 ℕ _).1 he ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

def pairOfSets (W : Rec) (P N : Set (J.obj W)) (hP : REPred (· ∈ code W '' P)) (hN : REPred (· ∈ code W '' N))
    (sep : Disjoint P N) : RecursivePairs.Object where
  carrier := W
  positive := ofCodedDomain W (code W '' P) hP
  negative := ofCodedDomain W (code W '' N) hN
  disjoint := by
    apply eq_of_support_eq
    rw [RangeFunctor.map_inf, RangeFunctor.map_bot, support_inf, support_bot, support_of_set, support_of_set]
    exact Set.disjoint_iff_inter_eq_empty.mp sep

theorem mapsTo_iff {W V : Rec} (a : Idem W) (b : Idem V) (f : W ⟶ V) (hf : isTotal f) :
    a ≤ Idem.pull f b ↔ Set.MapsTo (ArithmeticSetModelLaws.totalValue (J.map f) (inclusionRangeFunctor.map_total f hf))
      (support (inclusionRangeFunctor.mapIdem a)) (support (inclusionRangeFunctor.mapIdem b)) := by
  rw [le_iff_support_subset, RangeFunctor.map_pull, support_pull]
  let h := inclusionRangeFunctor.map_total f hf
  constructor
  · intro le x hx
    obtain ⟨y, hy, hb⟩ := le hx
    exact Part.mem_unique hy (ArithmeticSetModelLaws.totalValue_mem (J.map f) h x) ▸ hb
  · intro preserve x hx
    exact ⟨_, ArithmeticSetModelLaws.totalValue_mem (J.map f) h x, preserve hx⟩

theorem pair_morphism_iff (X Y : RecursivePairs.Object) (f : X.carrier ⟶ Y.carrier) (hf : isTotal f) :
    (∃ m : RecursivePairs.Hom X Y, m.map = f) ↔
      let value := ArithmeticSetModelLaws.totalValue (J.map f) (inclusionRangeFunctor.map_total f hf)
      Set.MapsTo value (support (inclusionRangeFunctor.mapIdem X.positive)) (support (inclusionRangeFunctor.mapIdem Y.positive)) ∧
      Set.MapsTo value (support (inclusionRangeFunctor.mapIdem X.negative)) (support (inclusionRangeFunctor.mapIdem Y.negative)) := by
  dsimp only
  rw [← mapsTo_iff X.positive Y.positive f hf, ← mapsTo_iff X.negative Y.negative f hf]
  exact ⟨fun ⟨m, hm⟩ => hm ▸ And.intro m.positive m.negative, fun h => ⟨⟨f, hf, h.1, h.2⟩, rfl⟩⟩

end CategoricalEssentialIncompleteness.V46.NumericalConditionals
