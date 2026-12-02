/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ExponentialListAlgebra

/-! # Length, entries and list membership for exponential sequence codes -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46

namespace CategoricalEssentialIncompleteness.V46.ExponentialLists

example : encode (3 : ℕ) = 2 ∧ decode (2 : ℕ) = 3 := singleton_one

example : Primrec (encode (M := ℕ)) := encode_primrec
example : Primrec (decode (M := ℕ)) := decode_primrec

example : 𝗣𝗔 ⊢ inverseSentence := inverse_PA
example : 𝗣𝗔 ⊢ coordinatesSentence := coordinates_PA

example {m : ℕ} (L : 𝚺₁.Semisentence 2) (D : Fin m → SyntacticPredicates.Carrier) :
    𝗣𝗔 ⊢ membershipSentence (FiniteSigmaOne.selectedEntry L D) := selected_entries_PA L D

example (L : 𝚺₁.Semisentence 2) (D : Fin 0 → SyntacticPredicates.Carrier) :
    𝗣𝗔 ⊢ emptySelectionSentence L D := empty_selection_PA L D

example (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] (B P : SyntacticPredicates.PredicateCategory T) :
    CategoryTheory.Limits.IsInitial ((algebra T B).withParameters P).asAlgebra :=
  (stableListAlgebra T B).stable P

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (w i : M) : length (encode w) = len w ∧ entry (encode w) i = nth w i :=
  ⟨length_encode w,entry_encode w i⟩

example (a w z : M) : decode (cons a w) = adjoin a (decode w) ∧
    append (cons a w) z = cons a (append w z) := ⟨decode_cons a w,append_cons a w z⟩

example (B : SyntacticPredicates.Carrier) (z : M) :
    (listCarrier B).val.Evalb ![z] ↔
      ∀ i < length z, B.val.Evalb ![entry z i] := listCarrier_eval B z

end CategoricalEssentialIncompleteness.V46.ExponentialLists
