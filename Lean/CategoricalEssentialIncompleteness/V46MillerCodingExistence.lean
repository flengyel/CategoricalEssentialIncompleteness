/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingUnanimity
public import CategoricalEssentialIncompleteness.V46MillerFixedPoint

/-! # Existence of a Miller sequence under a change of coding

The fixed point preceding Lemma 9.1 uses the original program index as its coordinate
for each effective enumeration and computable coding of names and rational outputs.
-/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleProgram

/-- A rational-valued sequence is computable when a total computable function supplies
numerical codes for its values. Rationals.q decodes a signed numerator and a positive
denominator. -/
def ComputableRationalSequence (q : ℕ → ℚ) : Prop :=
  ∃ encodeValue : ℕ → ℕ, Computable encodeValue ∧ ∀ n, Rationals.q (encodeValue n) = q n

/-- Existence also holds for a computable sequence of rational outputs that is not onto.
At each original coordinate d, apply the interval correspondence for its translated program. -/
theorem exists_miller {E : ℕ → Bits → ℕ → Part ℕ} (hE : EffectiveEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b)
    (q : ℕ → ℚ) (hq : ComputableRationalSequence q) :
    ∃ a : Point, ∀ d : ℕ, ∀ r : UnitInterval,
      (∀ p : Bits, decodeName b p = a → ∀ k : ℕ,
        ∃ j : ℕ, j ∈ E d p k ∧ |(q j : ℝ) - (r : ℝ)| < ((2 : ℝ)^k)⁻¹) → a d = r := by
  obtain ⟨output,ho,decode⟩ := hq
  obtain ⟨t,_,te⟩ := toCanonical hE
  let π := namePermutation b
  obtain ⟨v,_,ve⟩ := compiler (input := id) Computable.id
    (computable_inverse π (namePermutation_computable b hb)) ho
  let tr (d : ℕ) := v (t d)
  obtain ⟨a, ha⟩ := exists_coordinate_fixedPoint (fun d => coordinateInterval (tr d))
    (fun d => coordinateInterval_graph_closed (tr d)) (fun d => coordinateInterval_box (tr d))
  refine ⟨a, ?_⟩
  intro d r hr
  have hm : ∀ p ∈ representations a, ComputesReal (tr d) p r := by
    intro p hp k
    obtain ⟨j,hj,he⟩ := hr (p ∘ π.symm) ((decodeName_inverse b p).trans hp) k
    refine ⟨output j, ?_, ?_⟩
    · change output j ∈ numberedEval (v (t d)) p k
      rw [ve, te]
      exact (Part.mem_map_iff _).mpr ⟨j, hj, rfl⟩
    · simpa only [decode] using he
  simpa only [coordinateInterval_singleton hm, Set.mem_singleton_iff] using ha d

end CategoricalEssentialIncompleteness.V46.Miller.Coding
