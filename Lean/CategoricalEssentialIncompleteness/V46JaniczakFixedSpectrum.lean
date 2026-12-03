/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46JaniczakSignedTheory
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1

/-! # Signed class-size axioms for a fixed spectrum

In §1.5.3 the set D chooses the positive class-size sentences and its complement
chooses their negations. Querying both signs decides D from an enumeration of
the theory. Conversely a recursive D gives enumerable signed axioms and
enumerable theorems in the equivalence-relation language.

The canonical model of Murwanashyaka, Pakhomov and Visser, §4.1, has this
spectrum. The same decision criterion holds for its complete theory.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.Entailment Encodable
open Janiczak Janiczak.FOL Janiczak.NativeInput

open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Janiczak.FOL.FixedSpectrum

/-- Two computable queries to an enumerable set recognize a spectrum and its complement. -/
theorem recursive_of_size_queries (D : Set ℕ) (W : Set ℕ) (hW : REPred (· ∈ W))
    (positive : ∀ i, encode (sentence (Janiczak.Formula.sizeSentence i)) ∈ W ↔ i ∈ D)
    (negative : ∀ i, encode (sentence (Janiczak.Formula.sizeSentence i).neg) ∈ W ↔ i ∉ D) :
    ComputablePred (· ∈ D) := by
  have pos : Computable (fun i => encode (sentence (Janiczak.Formula.sizeSentence i))) :=
    (Coding.forward_primrec.to_comp.comp Janiczak.Formula.primrec_sizeSentence.to_comp).of_eq
      (fun i => Coding.forward_code _)
  have effective := Janiczak.Formula.Effective.neg Janiczak.Formula.primrec_sizeSentence
  have neg : Computable (fun i => encode (sentence (Janiczak.Formula.sizeSentence i).neg)) :=
    (Coding.forward_primrec.to_comp.comp effective.to_comp).of_eq (fun i => Coding.forward_code _)
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨(REPred.comp pos hW).of_eq positive,
    (REPred.comp neg hW).of_eq negative⟩

theorem signed_size_queries (D : Set ℕ) (i : ℕ) :
    ((theory (Signed D Dᶜ) ⊢ sentence (Janiczak.Formula.sizeSentence i)) ↔ i ∈ D) ∧
    ((theory (Signed D Dᶜ) ⊢ sentence (Janiczak.Formula.sizeSentence i).neg) ↔ i ∉ D) := by
  have hc : Janiczak.Consistent (Signed D Dᶜ) := Canonical.consistent_signed disjoint_compl_right
  have pos (h : i ∈ D) : Janiczak.Consequence (Signed D Dᶜ) (Janiczak.Formula.sizeSentence i) :=
    Janiczak.Consequence.of_mem (.pos h)
  have neg (h : i ∉ D) : Janiczak.Consequence (Signed D Dᶜ) (Janiczak.Formula.sizeSentence i).neg :=
    Janiczak.Consequence.of_mem (.neg h)
  simp only [← consequence_iff_provable]
  exact ⟨⟨fun h => by_contra fun nh => Janiczak.Consequence.compatible hc h (neg nh), pos⟩,
    ⟨fun h hi => Janiczak.Consequence.compatible hc (pos hi) h,neg⟩⟩

/-- The axiom codes of the signed theory for `D` and its complement are c.e. if and only if `D` is recursive. -/
theorem signed_axiom_words_iff_recursive (D : Set ℕ) :
    REPred (fun w => w ∈ encode '' theory (Signed D Dᶜ)) ↔ ComputablePred (· ∈ D) := by
  refine ⟨fun he => recursive_of_size_queries D _ he ?_ ?_, ?_⟩
  · intro i
    constructor
    · rintro ⟨_, h, eq⟩
      cases Encodable.encode_injective eq
      exact (signed_size_queries D i).1.mp (by_axm h)
    · exact fun h => ⟨_,Or.inr ⟨_,.pos h,rfl⟩,rfl⟩
  · intro i
    constructor
    · rintro ⟨_, h, eq⟩
      cases Encodable.encode_injective eq
      exact (signed_size_queries D i).2.mp (by_axm h)
    · exact fun h => ⟨_,Or.inr ⟨_,.neg h,rfl⟩,rfl⟩
  · intro h
    exact signed_axiom_words_enumerable h.to_re h.not.to_re

theorem completeTheory_proves_iff_valid {D : Set ℕ} (p : Janiczak.Formula) :
    (completeTheory D ⊢ sentence p) ↔ (canonical D).Valid p := by
  let M := canonical D
  let _ := M.inhabited
  let _ := FOL.model M
  let _ := FOL.equality_in_model M
  change (completeTheory D ⊢ sentence p) ↔ ∀ v : ℕ → M.Carrier, p.Holds M.rel v
  rw [completeTheory_proves]
  have native (v : ℕ → M.Carrier) :
      (named (sentence p)).Holds M.rel v ↔ Semiformula.Realize M.Carrier (sentence p) :=
    named_correct _ ![] v (fun i => i.elim0)
  constructor
  · intro h
    obtain ⟨v⟩ := M.hasValuation
    exact (FOL.sentence_models p).mp ((native v).mp (h v))
  · intro h v
    exact (native v).mpr ((FOL.sentence_models p).mpr h)

/-- The complete theory at the prescribed spectrum has c.e. theorems iff that spectrum is recursive. -/
theorem complete_theorem_words_iff_recursive (D : Set ℕ) :
    REPred (· ∈ TheoremWords (completeTheory D)) ↔ ComputablePred (· ∈ D) := by
  refine ⟨fun he => recursive_of_size_queries D _ he ?_ ?_,
    fun h => (computable_completeTheory_words h).to_re⟩
  · intro i
    rw [theorem_word,completeTheory_proves_iff_valid]
    have e (v : ℕ → (canonical D).Carrier) :
        (Janiczak.Formula.sizeSentence i).Holds (canonical D).rel v ↔ i ∈ D :=
      (Janiczak.Formula.holds_sizeSentence _ _ _).trans (Canonical.spectrum _)
    obtain ⟨v⟩ := (canonical D).hasValuation
    exact ⟨fun h => (e v).mp (h v),fun h w => (e w).mpr h⟩
  · intro i
    rw [theorem_word,completeTheory_proves_iff_valid]
    have e (v : ℕ → (canonical D).Carrier) :
        (Janiczak.Formula.sizeSentence i).neg.Holds (canonical D).rel v ↔ i ∉ D :=
      not_congr ((Janiczak.Formula.holds_sizeSentence _ _ _).trans (Canonical.spectrum _))
    obtain ⟨v⟩ := (canonical D).hasValuation
    exact ⟨fun h => (e v).mp (h v),fun h w => (e w).mpr h⟩

private theorem binary_relations {k c : ℕ} :
    c ∈ Set.range (encode : L.Rel k → ℕ) ↔ k = 2 ∧ (c = 0 ∨ c = 1) := by
  constructor
  · rintro ⟨r,rfl⟩
    cases r with
    | eq => exact ⟨rfl,Or.inl rfl⟩
    | mem => exact ⟨rfl,Or.inr rfl⟩
  · rintro ⟨rfl,rfl|rfl⟩
    · exact ⟨Language.Set.Rel.eq,rfl⟩
    · exact ⟨Language.Set.Rel.mem,rfl⟩

private instance : L.LORDefinable where
  func := .mkSigma “k f. 0 = 1”
  rel := .mkSigma “k r. k = 2 ∧ (r = 0 ∨ r = 1)”
  func_iff {k c} := by
    constructor
    · rintro ⟨f,-⟩
      exact Empty.elim f
    · simp
  rel_iff {k c} := by simpa [models_iff] using! @binary_relations k c

/-- If the axiom codes are c.e., so are the codes of provable sentences in the class-size language. -/
theorem theorem_words_enumerable {T : Theory L} (axioms : REPred (· ∈ encode '' T)) :
    REPred (· ∈ TheoremWords T) := by
  let _ : T.RE := ⟨(REPred.comp Computable.encode axioms).of_eq (fun φ => by simp)⟩
  have proof : REPred (Provable T.craig (V := ℕ)) := rePred_iff_sigma1.mpr inferInstance
  have valid : REPred (fun w : ℕ => ∃ φ : Sentence L, encode φ = w) :=
    (primrec_validWord.comp ((Primrec.const 0).pair Primrec.id)).computablePred.to_re
  apply (valid.and proof).of_eq
  intro w
  constructor
  · rintro ⟨⟨φ,rfl⟩,hp⟩
    rw [← Sentence.quote_eq_encode_nat,provable_iff_provable] at hp
    exact ⟨φ,rfl,(inferInstance : T.craig ⪯ T).wk hp⟩
  · rintro ⟨φ,rfl,hp⟩
    refine ⟨⟨φ,rfl⟩,?_⟩
    rw [← Sentence.quote_eq_encode_nat,provable_iff_provable]
    exact (inferInstance : T ⪯ T.craig).wk hp

/-- The theorem codes of the signed theory for `D` and its complement are c.e. if and only if `D` is recursive. -/
theorem signed_theorem_words_iff_recursive (D : Set ℕ) :
    REPred (· ∈ TheoremWords (theory (Signed D Dᶜ))) ↔ ComputablePred (· ∈ D) := by
  refine ⟨fun h => recursive_of_size_queries D _ h ?_ ?_,
    fun h => theorem_words_enumerable ((signed_axiom_words_iff_recursive D).mpr h)⟩
  · exact fun i => (theorem_word _ _).trans (signed_size_queries D i).1
  · exact fun i => (theorem_word _ _).trans (signed_size_queries D i).2

end Janiczak.FOL.FixedSpectrum
