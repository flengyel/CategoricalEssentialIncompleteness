/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ExponentialProjections
public import CategoricalEssentialIncompleteness.V46SyntacticSyntaxWords

/-! # The list codes in Lemma 6.4 and Proposition 6.6

Prepending a number uses the exponential product pairing of Section 6.1.
The arithmetic vector used by the list algebra uses a square pairing.
Folding a vector by exponential pairing preserves every entry, including in a
list whose length is nonstandard. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.ExponentialLists

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma “o. o = 0”
  adjoin := let G := ExponentialPairing.graph
    .mkSigma “o x w z. ∃ p, !G.val p x z ∧ o = p + 1”

def encodeGraph : 𝚺₁.Semisentence 2 := blueprint.resultDef

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def cons (a w : M) : M := ExponentialPairing.code a w + 1

def construction : VecRec.Construction M blueprint where
  nil _ := 0
  adjoin _ x _ ih := cons x ih
  nil_defined := .mk fun v => by simp [blueprint]
  adjoin_defined := .mk fun v => by simp [blueprint, cons]

/-- Convert an arithmetic vector to the exponential list code. -/
def encode (w : M) : M := construction.result ![] w

@[simp] theorem encode_nil : encode (0 : M) = 0 := by simp [encode, construction]
@[simp] theorem encode_adjoin (a w : M) : encode (adjoin a w) = cons a (encode w) := by
  simp [encode, construction]

instance encode_defined : 𝚺₁-Function₁ (encode : M → M) via encodeGraph :=
  construction.result_defined

instance encode_definable : 𝚺₁-Function₁ (encode : M → M) := encode_defined.to_definable

instance encode_definable' (Γ m) : Γ-[m+1]-Function₁ (encode : M → M) :=
  encode_definable.of_sigmaOne

@[simp] theorem encodeGraph_eval (z w : M) : encodeGraph.val.Evalb ![z,w] ↔ z = encode w :=
  encode_defined.iff

theorem cons_injective {a b w v : M} (h : cons a w = cons b v) : a = b ∧ w = v :=
  ExponentialPairing.code_injective (add_right_cancel h)

theorem cons_pos (a w : M) : 0 < cons a w := by unfold cons; exact by simp
theorem tail_lt_cons (a w : M) : w < cons a w :=
  lt_of_le_of_lt (ExponentialPairing.code_bounds a w).2 (lt_add_one _)

theorem encode_injective : Function.Injective (encode : M → M) := by
  intro w
  induction w using adjoin_ISigma1.pi1_succ_induction
  · definability
  case nil =>
    intro v h
    rcases nil_or_adjoin v with rfl | ⟨a,v,rfl⟩
    · rfl
    · exact ((ne_of_gt (cons_pos a (encode v))) (by simpa using h.symm)).elim
  case adjoin a w ih =>
    intro v h
    rcases nil_or_adjoin v with rfl | ⟨b,v,rfl⟩
    · exact ((ne_of_gt (cons_pos a (encode w))) (by simpa using h)).elim
    · rw [encode_adjoin, encode_adjoin] at h
      obtain ⟨rfl,hv⟩ := cons_injective h
      rw [ih hv]

theorem encode_surjective : Function.Surjective (encode : M → M) := by
  intro z
  induction z using ISigma1.sigma1_order_induction
  · definability
  case ind z ih =>
    rcases zero_or_succ z with rfl | ⟨p,rfl⟩
    · exact ⟨0,encode_nil⟩
    · obtain ⟨a,t,rfl⟩ := ExponentialPairing.code_surjective p
      obtain ⟨w,hw⟩ := ih t (tail_lt_cons a t)
      exact ⟨adjoin a w,by rw [encode_adjoin,hw]; rfl⟩

/-- Decode an exponential list into the arithmetic vector with the same entries. -/
def decode (z : M) : M := Classical.choose (encode_surjective z)

@[simp] theorem encode_decode (z : M) : encode (decode z) = z :=
  Classical.choose_spec (encode_surjective z)

@[simp] theorem decode_encode (w : M) : decode (encode w) = w :=
  encode_injective (encode_decode (encode w))

@[simp] theorem decode_nil : decode (0 : M) = 0 := encode_injective (by simp)
@[simp] theorem decode_cons (a z : M) : decode (cons a z) = adjoin a (decode z) :=
  encode_injective (by simp)

theorem singleton_one : encode (3 : ℕ) = 2 ∧ decode (2 : ℕ) = 3 := by
  have ha : adjoin (1 : ℕ) 0 = 3 := by norm_num [adjoin, Arithmetic.pair]
  have hb : cons (1 : ℕ) 0 = 2 := by rw [cons, ExponentialPairing.code_nat]; decide
  have h := encode_adjoin (1 : ℕ) 0
  rw [ha,encode_nil,hb] at h
  exact ⟨h, by rw [← h,decode_encode]⟩

/-- The first argument is the output of the conversion. -/
def decodeGraph : 𝚺₁.Semisentence 2 := let E := encodeGraph
  .mkSigma “w z. !E.val z w”

@[simp] theorem decodeGraph_eval (w z : M) : decodeGraph.val.Evalb ![w,z] ↔ w = decode z := by
  have he : z = encode w ↔ w = decode z :=
    ⟨fun h => by rw [h,decode_encode],fun h => by rw [h,encode_decode]⟩
  simpa [decodeGraph] using he

instance decode_defined : 𝚺₁-Function₁ (decode : M → M) via decodeGraph := .mk fun v => by
  change _ ↔ v 0 = decode (v 1)
  conv_lhs => rw [Matrix.fun_eq_vec_two v]
  exact decodeGraph_eval _ _

instance decode_definable : 𝚺₁-Function₁ (decode : M → M) := decode_defined.to_definable

/-- The length and entry functions for Section 6.3 use the exponential cons equation. -/
def length (z : M) : M := len (decode z)
def entry (z i : M) : M := nth (decode z) i
def append (z v : M) : M := encode (SyntacticSyntax.Words.append (decode z) (decode v))

@[simp] theorem length_nil : length (0 : M) = 0 := by simp [length]
@[simp] theorem length_cons (a z : M) : length (cons a z) = length z + 1 := by simp [length]
@[simp] theorem entry_nil (i : M) : entry 0 i = 0 := by simp [entry]
@[simp] theorem entry_cons_zero (a z : M) : entry (cons a z) 0 = a := by simp [entry]
@[simp] theorem entry_cons_succ (a z i : M) : entry (cons a z) (i + 1) = entry z i := by
  simp [entry]

@[simp] theorem append_nil (z : M) : append 0 z = z := by simp [append]
@[simp] theorem append_cons (a z v : M) : append (cons a z) v = cons a (append z v) := by
  simp [append]

@[simp] theorem length_encode (w : M) : length (encode w) = len w := by simp [length]
@[simp] theorem entry_encode (w i : M) : entry (encode w) i = nth w i := by simp [entry]

def inverseSentence : ArithmeticSentence := let E := encodeGraph; let D := decodeGraph
  “(∀ z, ∃ w, !D.val w z ∧ ∀ v, (!E.val v w ↔ v = z)) ∧
   (∀ w, ∃ z, !E.val z w ∧ ∀ v, (!D.val v z ↔ v = w))”

theorem inverse_PA : 𝗣𝗔 ⊢ inverseSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  simp [inverseSentence]

def lengthGraph : 𝚺₁.Semisentence 2 := let D := decodeGraph
  .mkSigma “l z. ∃ w, !D.val w z ∧ !lenDef.val l w”

def entryGraph : 𝚺₁.Semisentence 3 := let D := decodeGraph
  .mkSigma “e z i. ∃ w, !D.val w z ∧ !nthDef.val e w i”

@[simp] theorem lengthGraph_eval (l z : M) : lengthGraph.val.Evalb ![l,z] ↔ l = length z := by
  simp [lengthGraph, length]
@[simp] theorem entryGraph_eval (e z i : M) : entryGraph.val.Evalb ![e,z,i] ↔ e = entry z i := by
  simp [entryGraph, entry]

def coordinatesSentence : ArithmeticSentence :=
  let E := encodeGraph; let L := lengthGraph; let A := entryGraph
  “∀ z w, !E.val z w →
    (∀ l, (!L.val l z ↔ !lenDef.val l w)) ∧ ∀ i e, (!A.val e z i ↔ !nthDef.val e w i)”

theorem coordinates_PA : 𝗣𝗔 ⊢ coordinatesSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  simp [coordinatesSentence]
  rintro _ w rfl
  simp

def listCarrier (C : SyntacticPredicates.Carrier) : SyntacticPredicates.Carrier :=
  let D := decodeGraph
  let L := FiniteSigmaOne.finiteMembership C
  .mkSigma “z. ∃ w, !D.val w z ∧ !L.val w”

theorem listCarrier_eval (C : SyntacticPredicates.Carrier) (z : M) :
    (listCarrier C).val.Evalb ![z] ↔
      ∀ i < length z, C.val.Evalb ![entry z i] := by
  simp [listCarrier, length, entry]
  exact (FiniteSigmaOne.finite_membership_model C (decode z)).symm.trans
    (FiniteSigmaOne.allEntriesCondition_eval C (decode z))

end CategoricalEssentialIncompleteness.V46.ExponentialLists
