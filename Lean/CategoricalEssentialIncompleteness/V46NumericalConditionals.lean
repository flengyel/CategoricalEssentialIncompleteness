/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.DisjointJoins
public import CategoricalEssentialIncompleteness.ClassicalRanges
public import CategoricalEssentialIncompleteness.V46ArithmeticSentenceInseparabilityConditional
public import CategoricalEssentialIncompleteness.V46ArithmeticDiagonalCodesModels
public import CategoricalEssentialIncompleteness.V46PrintedObjectCodingModels

/-! # The numerical conditional on complementary domains in Rec -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.CoprodStruct CategoryTheory.HasCoproducts
open FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.NumericalConditionals
open ClassicalPrograms ArithmeticSentenceInseparability

abbrev code (W : Rec) := PrintedObjectCoding.value ℕ (objectCode W.base)

private theorem coded_graph {W V : Rec} (f : W.base ⟶ V.base) (x : J.obj W) (y : J.obj V) :
    y ∈ (Q.map f).val x ↔ code V y ∈ (Q.map ((PrintedObjectCoding.comparison 𝗣𝗔).map f).hom).val (code W x) :=
  (ArithmeticDiagonalCodes.mem_model_relation ℕ f x y).trans
    ((PrintedObjectCoding.comparison_model 𝗣𝗔 ℕ f x y).symm.trans
      (ArithmeticDiagonalCodes.mem_model_relation ℕ ((PrintedObjectCoding.comparison 𝗣𝗔).map f).hom
        (code W x) (code V y)).symm)

def codedDomain {W : Rec} (c : Idem W) : Set ℕ :=
  code W '' support (inclusionRangeFunctor.mapIdem c)

theorem mem_codedDomain {W : Rec} (c : Idem W) (x : J.obj W) :
    code W x ∈ codedDomain c ↔ x ∈ support (inclusionRangeFunctor.mapIdem c) := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (PrintedObjectCoding.value_bijective 𝗣𝗔 ℕ (objectCode W.base)).1 he ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem codedDomain_enumerable {W : Rec} (c : Idem W) : REPred (· ∈ codedDomain c) := by
  obtain ⟨f, hf⟩ := exists_source c.hom
  let u : U ⟶ U := Q.map ((PrintedObjectCoding.comparison 𝗣𝗔).map f).hom
  have h : REPred (fun n : ℕ => n ∈ u.val n) := REPred.comp (Computable.id.pair Computable.id)
    (ClassicalRecursion.partrec_graph_enumerable (omegaArrow_partrec u))
  apply h.of_eq
  intro n
  obtain ⟨x, rfl⟩ := (PrintedObjectCoding.value_bijective 𝗣𝗔 ℕ (objectCode W.base)).2 n
  rw [mem_codedDomain]
  have he := (coded_graph (W := W) (V := W) f x x).symm
  rw [hf] at he
  exact he.trans ((mem_idem (inclusionRangeFunctor.mapIdem c) x x).trans (and_iff_left rfl))

theorem codedDomain_complement {W : Rec} {c c' : Idem W} (hc : Complementary c c') :
    codedDomain c' = (codedDomain c)ᶜ := by
  have pair := inclusionRangeFunctor.map_complementary hc
  have hi := congrArg support pair.disjoint
  have hu := congrArg support pair.cover
  rw [support_inf, support_bot] at hi
  rw [support_sup, support_top] at hu
  ext n
  obtain ⟨x, rfl⟩ := (PrintedObjectCoding.value_bijective 𝗣𝗔 ℕ (objectCode W.base)).2 n
  rw [Set.mem_compl_iff, mem_codedDomain, mem_codedDomain]
  constructor
  · intro hn hp
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hi) hp hn
  · intro hp
    have hx : x ∈ support (inclusionRangeFunctor.mapIdem c) ∪ support (inclusionRangeFunctor.mapIdem c') := by
      rw [hu]
      exact Set.mem_univ x
    exact hx.resolve_left hp

/-- On the full range of the object coding, parallel enumeration decides which domain contains the input. -/
theorem codedDomain_decidable {W : Rec} {c c' : Idem W} (hc : Complementary c c') :
    ComputablePred (· ∈ codedDomain c) := by
  have hn := codedDomain_enumerable c'
  rw [codedDomain_complement hc] at hn
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨codedDomain_enumerable c, hn⟩

/-- The two branches send an input to the second and first copy of itself, respectively. -/
theorem source_conditional {W : Rec} (c c' : Idem W) (hc : Complementary c c') :
    ∃ s : W ⟶ coprod W W, isTotal s ∧
      c.hom ≫ s = c.hom ≫ i1 W W ∧ c'.hom ≫ s = c'.hom ≫ i0 W W := by
  obtain ⟨g, hg, hagree⟩ := ComputablePred.computable_iff.mp (codedDomain_decidable hc)
  have pos (x : J.obj W) : g (code W x) = true ↔ x ∈ support (inclusionRangeFunctor.mapIdem c) :=
    (congrFun hagree _).symm.to_iff.trans (mem_codedDomain c x)
  have neg (x : J.obj W) (hx : x ∈ support (inclusionRangeFunctor.mapIdem c')) : g (code W x) = false := by
    have hn := (mem_codedDomain c' x).mpr hx
    rw [codedDomain_complement hc] at hn
    cases he : g (code W x) with
    | false => rfl
    | true => exact False.elim (hn ((mem_codedDomain c x).mpr ((pos x).mp he)))
  let value (x : J.obj W) : J.obj (coprod W W) := cond (g (code W x)) (Sum.inr x) (Sum.inl x)
  have encoded (x : J.obj W) : code (coprod W W) (value x) = reversedCode g (code W x) := by
    unfold value reversedCode
    cases g (code W x) <;> rfl
  obtain ⟨u, hu⟩ := represents_partrec _ (reversedCode_computable g hg).partrec
  let F := PrintedObjectCoding.comparison 𝗣𝗔
  let normalized : F.obj W.base ⟶ F.obj (coprod W W).base := InducedCategory.homMk u
  obtain ⟨f, hf⟩ := F.map_surjective normalized
  let s : W ⟶ coprod W W := Q.map f
  have output (x : J.obj W) : s.val x = Part.some (value x) := by
    apply Part.ext
    intro y
    rw [show (y ∈ s.val x) ↔ _ from coded_graph (W := W) (V := coprod W W) f x y, hf]
    change code (coprod W W) y ∈ standardFunctor.map u (code W x) ↔ _
    rw [hu]
    change code (coprod W W) y ∈ Part.some (reversedCode g (code W x)) ↔ y ∈ Part.some (value x)
    rw [Part.mem_some_iff, Part.mem_some_iff, ← encoded]
    exact (PrintedObjectCoding.value_bijective 𝗣𝗔 ℕ _).1.eq_iff
  refine ⟨s, ?_, ?_, ?_⟩
  · apply J.map_injective
    rw [J_rst, CategoryTheory.Functor.map_id]
    apply PFun.ext
    intro x y
    rw [mem_rst, mem_id]
    apply and_iff_right
    exact ⟨value x, Part.eq_some_iff.mp (output x)⟩
  · apply J.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    apply PFun.ext
    intro x y
    rw [mem_comp, mem_comp]
    refine exists_congr fun z => and_congr_right fun hz => ?_
    obtain ⟨hx, he⟩ := (mem_idem (inclusionRangeFunctor.mapIdem c) x z).mp hz
    subst z
    change y ∈ s.val x ↔ y ∈ Part.some (Sum.inr x)
    rw [output]
    simp [value, (pos x).mpr hx]
  · apply J.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    apply PFun.ext
    intro x y
    rw [mem_comp, mem_comp]
    refine exists_congr fun z => and_congr_right fun hz => ?_
    obtain ⟨hx, he⟩ := (mem_idem (inclusionRangeFunctor.mapIdem c') x z).mp hz
    subst z
    change y ∈ s.val x ↔ y ∈ Part.some (Sum.inl x)
    rw [output]
    simp [value, neg x hx]

end CategoricalEssentialIncompleteness.V46.NumericalConditionals
