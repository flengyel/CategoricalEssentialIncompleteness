/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ExponentialListsPrimrec
public import CategoricalEssentialIncompleteness.V46SelectorGraph

/-! # Finite membership and witness sequences in Lemma 6.4

Both the entries and the witnesses use the exponential sequence code. The
selector is any binary Σ₁ formula and the finite family may be empty. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates

namespace CategoricalEssentialIncompleteness.V46.ExponentialLists

def allEntries (C : Carrier) : ArithmeticSemisentence 1 := let L := lengthGraph; let A := entryGraph
  “z. ∀ l, !L.val l z → ∀ i < l, ∀ x, !A.val x z i → !C.val x”

def witnesses (C : Carrier) : ArithmeticSemisentence 1 :=
  let L := lengthGraph; let A := entryGraph; let R := FiniteSigmaOne.witnessMatrix C
  “z. ∃ b l, !L.val l z ∧ !L.val l b ∧
    ∀ i < l, ∃ x w, !A.val x z i ∧ !A.val w b i ∧ !R.val w x”

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp] theorem allEntries_eval (C : Carrier) (z : M) :
    (allEntries C).Evalb ![z] ↔ ∀ i < length z, C.val.Evalb ![entry z i] := by
  simp [allEntries]

theorem witnesses_eval (C : Carrier) (z : M) :
    (witnesses C).Evalb ![z] ↔ (allEntries C).Evalb ![z] := by
  simp only [allEntries_eval]
  have hdef : (witnesses C).Evalb ![z] ↔ ∃ b : M, length z = length b ∧
      ∀ i < length z, (FiniteSigmaOne.witnessMatrix C).val.Evalb ![entry b i,entry z i] := by
    simp [witnesses]
  rw [hdef]
  constructor
  · rintro ⟨b,_,h⟩ i hi
    exact (FiniteSigmaOne.witnessMatrix_eval C _).mpr ⟨entry b i,h i hi⟩
  · intro h
    obtain ⟨b,hb,hw⟩ := FiniteSigmaOne.witnessVector_exists (FiniteSigmaOne.witnessMatrix C)
      (decode z) (fun i hi => (FiniteSigmaOne.witnessMatrix_eval C _).mp (h i hi))
    exact ⟨encode b, by simpa [length] using hb.symm,
      fun i hi => by simpa [entry] using (hw i hi).2.2⟩

def membershipSentence (C : Carrier) : ArithmeticSentence :=
  let L := listCarrier C; let A := allEntries C; let W := witnesses C
  “∀ z, (!L.val z ↔ !A z) ∧ (!W z ↔ !A z)”

theorem membership_PA (C : Carrier) : 𝗣𝗔 ⊢ membershipSentence C := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  simp [membershipSentence, witnesses_eval, listCarrier_eval]

theorem selected_entries {m : ℕ} (L : 𝚺₁.Semisentence 2) (D : Fin m → Carrier) (z : M) :
    (listCarrier (FiniteSigmaOne.selectedEntry L D)).val.Evalb ![z] ↔
      ∀ i < length z, ∃ j : Fin m, L.val.Evalb ![entry z i, ORingStructure.numeral j.val] ∧
        (D j).val.Evalb ![entry z i] := by
  simp [listCarrier_eval, FiniteSigmaOne.selectedEntry_eval]

theorem selected_entries_PA {m : ℕ} (L : 𝚺₁.Semisentence 2) (D : Fin m → Carrier) :
    𝗣𝗔 ⊢ membershipSentence (FiniteSigmaOne.selectedEntry L D) :=
  membership_PA _

theorem empty_selection (L : 𝚺₁.Semisentence 2) (D : Fin 0 → Carrier) (z : M) :
    (listCarrier (FiniteSigmaOne.selectedEntry L D)).val.Evalb ![z] ↔ length z = 0 := by
  rw [selected_entries]
  constructor
  · intro h
    by_contra hn
    obtain ⟨j,_⟩ := h 0 (pos_iff_ne_zero.mpr hn)
    exact j.elim0
  · intro h i hi
    simp [h] at hi

def emptySelectionSentence (L : 𝚺₁.Semisentence 2) (D : Fin 0 → Carrier) : ArithmeticSentence :=
  let B := listCarrier (FiniteSigmaOne.selectedEntry L D); let A := lengthGraph
  “∀ z, !B.val z ↔ !A.val 0 z”

theorem empty_selection_PA (L : 𝚺₁.Semisentence 2) (D : Fin 0 → Carrier) :
    𝗣𝗔 ⊢ emptySelectionSentence L D := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  simp [emptySelectionSentence,empty_selection,eq_comm]

end CategoricalEssentialIncompleteness.V46.ExponentialLists
