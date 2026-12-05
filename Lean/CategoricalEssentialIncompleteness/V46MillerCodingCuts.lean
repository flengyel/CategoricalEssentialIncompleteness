/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingIndices
public import CategoricalEssentialIncompleteness.V46MillerCodingRationals
public import CategoricalEssentialIncompleteness.V46MillerCutReduction
public import CategoricalEssentialIncompleteness.V46MillerCutInseparability

/-! # The two cuts in a Miller sequence

The diagonal computations in §9 give the reduction to the lower and upper cuts
for the chosen oracle-program and rational enumerations.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleProgram
attribute [instance 2000] Uniform.nativeRestriction

def MillerAt (E : ℕ → Bits → ℕ → Part ℕ) (b : ℕ × ℕ ≃ ℕ) (q : ℕ → ℚ) (a : Point) : Prop :=
  ∀ d : ℕ, ∀ r : Set.Icc (0 : ℝ) 1,
    (∀ p : Bits, decodeName b p = a → ∀ k : ℕ,
      ∃ j : ℕ, j ∈ E d p k ∧ |(q j : ℝ) - (r : ℝ)| < ((2 : ℝ)^k)⁻¹) → a d = r

/-- A computable map `t` sends each index `e` to a coordinate of the Miller point
equal to the separating real for `e`. The map depends on the numbering and the
codings of names and rational numbers and works for every such point. -/
theorem separating_coordinates {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (q : ℕ → ℚ) (onto : Function.Surjective q)
    (hq : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, Rationals.q (f n) = q n) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ a : Point, MillerAt E b q a →
      ∀ e, a (t e) = Cut.separatingPoint e a := by
  obtain ⟨given,hg,he⟩ := hq
  obtain ⟨out,ho,oe⟩ := rationalOutput onto hg he
  obtain ⟨d,approx⟩ := Cut.separatingReal_program
  obtain ⟨v,_,ve⟩ := compiler (input := id) Computable.id (namePermutation_computable b hb) ho
  obtain ⟨u,ue⟩ := h.universal (v d)
  obtain ⟨s,hs,se⟩ := h.parameter
  refine ⟨s u, hs.comp (Computable.const u) Computable.id, ?_⟩
  intro a ha e
  apply ha
  intro p hp k
  obtain ⟨i,hi,err⟩ := approx (p ∘ namePermutation b) e k
  refine ⟨out i, ?_, ?_⟩
  · rw [se, ue, ve]
    exact (Part.mem_map_iff _).mpr ⟨i, hi, rfl⟩
  · have hp' := (decodeName_canonical b p).trans hp
    simpa only [oe, hp', Cut.separatingPoint] using err

private theorem cut_iff {a : Point} {t : ℕ → ℕ} (ht : ∀ e, a (t e) = Cut.separatingPoint e a)
    (e : ℕ) :
    (t e ∈ CutDigits.lowerCut a ↔ ∃ m, m ∈ Unanimity.tau a e e ∧ m % 2 = 0) ∧
    (t e ∈ CutDigits.upperCut a ↔ ∃ m, m ∈ Unanimity.tau a e e ∧ m % 2 = 1) := by
  change ((a (t e) : ℝ) < 1/2 ↔ _) ∧ (1/2 < (a (t e) : ℝ) ↔ _)
  rw [ht e]
  have hl := Cut.separatingReal_lt_half e a
  have hu := Cut.separatingReal_gt_half e a
  change Cut.separatingReal e a < 1/2 ↔ ∃ m, m%2=0 ∧ m ∈ Unanimity.tau a e e at hl
  change 1/2 < Cut.separatingReal e a ↔ ∃ m, m%2=1 ∧ m ∈ Unanimity.tau a e e at hu
  exact ⟨by simpa only [Cut.separatingPoint, and_comm] using hl,
         by simpa only [Cut.separatingPoint, and_comm] using hu⟩

/-- Under one computable map, the preimages of the lower and upper cuts consist of the
indices with a common even or odd diagonal output, respectively, across all names of the point. -/
theorem cut_reduction {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (q : ℕ → ℚ) (onto : Function.Surjective q)
    (hq : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, Rationals.q (f n) = q n) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ a : Point, MillerAt E b q a →
      t ⁻¹' CutDigits.lowerCut a = {e | ∃ m, (∀ p, decodeName b p = a → m ∈ E e p e) ∧ m%2=0} ∧
      t ⁻¹' CutDigits.upperCut a = {e | ∃ m, (∀ p, decodeName b p = a → m ∈ E e p e) ∧ m%2=1} := by
  obtain ⟨t,ht,hc⟩ := separating_coordinates h b hb q onto hq
  obtain ⟨r,hr,rd⟩ := diagonal h.toEffectiveEnumeration b hb
  refine ⟨t ∘ r, ht.comp hr, ?_⟩
  intro a ha
  constructor
  · apply Set.ext
    intro e
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, ← rd] using
      (cut_iff (hc a ha) (r e)).1
  · apply Set.ext
    intro e
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, ← rd] using
      (cut_iff (hc a ha) (r e)).2

/-- Inseparability in the category of uniform partial functions on this
same point, for which the recoding preserves the represented morphisms. -/
theorem cuts_inseparable {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (q : ℕ → ℚ) (onto : Function.Surjective q)
    (hq : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, Rationals.q (f n) = q n)
    (a : Point) (ha : MillerAt E b q a) :
    Inseparable (CutDigits.lowerIdem a) (CutDigits.upperIdem a) := by
  obtain ⟨t,ht,hc⟩ := separating_coordinates h b hb q onto hq
  apply CutInseparability.cuts_inseparable_of_recursive_reduction a t ht
  · exact Set.ext (fun e =>
      ((cut_iff (hc a ha) e).1).trans (CutInseparability.diagonal0_support a e).symm)
  · exact Set.ext (fun e =>
      ((cut_iff (hc a ha) e).2).trans (CutInseparability.diagonal1_support a e).symm)

end CategoricalEssentialIncompleteness.V46.Miller.Coding
