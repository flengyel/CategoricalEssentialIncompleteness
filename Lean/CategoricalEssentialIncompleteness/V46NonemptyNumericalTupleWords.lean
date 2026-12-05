/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalTuples
public import CategoricalEssentialIncompleteness.EnumerableWords

/-! # Nonempty numerical words in each tuple dimension

In Section 10, the encoding takes a word of tuples to the code of its
nonempty list of numerical tuple codes. In dimension zero its valid letters
are exactly the zero code.
-/
@[expose] public section
noncomputable section

open Encodable
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.NumericalTuples

/-- The assigned code of a word of m-tuples. -/
def wordCode (m : ℕ) (w : List (Tuple m)) : ℕ :=
  WordCoding.encode (w.map (code m))

/-- A scalar belongs to W_m if all letters of its nonempty decoding are m-tuple codes. -/
def wordCodes (m : ℕ) : Set ℕ := {n | ∀ k ∈ WordCoding.decode n, k ∈ codeSet m}

theorem wordCode_computable (m : ℕ) : Computable (wordCode m) := by
  apply WordCoding.encode_computable.comp
  exact (Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂).to_comp

theorem wordCodes_recursive (m : ℕ) : ComputablePred (· ∈ wordCodes m) := by
  let P : List ℕ → Prop := fun w => ∀ k ∈ w, k ∈ codeSet m
  have hp : PrimrecPred P := PrimrecPred.forall_mem_list (Primcodable.mem_range_encode (α := Tuple m))
  obtain ⟨d,hd⟩ := hp.computablePred
  exact ⟨fun n => d (WordCoding.decode n),hd.comp WordCoding.decode_computable⟩

theorem decode_wordCode (m : ℕ) (w : List (Tuple m)) (h : w ≠ []) :
    WordCoding.decode (wordCode m w) = w.map (code m) :=
  WordCoding.decode_encode _ (by simpa using h)

theorem wordCode_mem (m : ℕ) (w : List (Tuple m)) (h : w ≠ []) :
    wordCode m w ∈ wordCodes m := by
  intro k hk
  rw [decode_wordCode m w h] at hk
  obtain ⟨v,_,hv⟩ := List.mem_map.mp hk
  exact ⟨v,hv⟩

private theorem list_of_valid_letters (m : ℕ) (w : List ℕ)
    (h : ∀ k ∈ w, k ∈ codeSet m) : ∃ v : List (Tuple m), v.map (code m)=w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨b,he⟩ := h a (by simp)
    obtain ⟨v,hv⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    exact ⟨b::v,by simp [he,hv]⟩

theorem wordCode_bijective (m : ℕ) :
    Function.Bijective (fun w : {v : List (Tuple m) // v≠[]} =>
      (⟨wordCode m w.val,wordCode_mem m w.val w.property⟩ : wordCodes m)) := by
  constructor
  · intro w v he
    have eq := congrArg (fun z : wordCodes m => WordCoding.decode z.val) he
    change WordCoding.decode (wordCode m w.val)=WordCoding.decode (wordCode m v.val) at eq
    rw [decode_wordCode m _ w.property,decode_wordCode m _ v.property] at eq
    exact Subtype.ext (List.map_injective_iff.mpr (code_injective m) eq)
  · intro n
    obtain ⟨w,hw⟩ := list_of_valid_letters m (WordCoding.decode n.val) n.property
    have hne : w≠[] := by
      intro he
      apply WordCoding.decode_ne_nil n.val
      simpa [he] using hw.symm
    refine ⟨⟨w,hne⟩,Subtype.ext ?_⟩
    change WordCoding.encode (w.map (code m))=n.val
    rw [hw,WordCoding.encode_decode]

def wordLength (n : ℕ) : ℕ := (WordCoding.decode n).length
def wordEntry (n k : ℕ) : Option ℕ :=
  let w := WordCoding.decode n
  w[k]?

theorem wordLength_computable : Computable wordLength :=
  Primrec.list_length.to_comp.comp WordCoding.decode_computable

theorem wordEntry_computable : Computable₂ wordEntry :=
  Primrec.list_getElem?.to_comp.comp (WordCoding.decode_computable.comp Computable.fst) Computable.snd

theorem wordLength_code (m : ℕ) (w : List (Tuple m)) (h : w≠[]) :
    wordLength (wordCode m w)=w.length := by simp [wordLength,decode_wordCode m w h]

theorem wordEntry_code (m : ℕ) (w : List (Tuple m)) (h : w≠[]) (i : ℕ) :
    wordEntry (wordCode m w) i = w[i]?.map (code m) := by
  simp [wordEntry,decode_wordCode m w h]

theorem wordCodes_zero (n : ℕ) : n ∈ wordCodes 0 ↔ ∀ k ∈ WordCoding.decode n, k=0 := by
  simp [wordCodes,codeSet_zero]

/-- Nonempty words on a c.e. tuple carrier form the printed object of dimension one. -/
def numericalWords (C : Object) : Object := unary ⟨EnumerableCarriers.words (codedCarrier C)⟩

theorem numericalWords_dimension (C : Object) : (numericalWords C).dimension=1 := rfl

theorem mem_numericalWords (C : Object) (n : ℕ) :
    n ∈ (numericalWords C).support ↔ ∀ k ∈ WordCoding.decode n, k ∈ codedSupport C :=
  EnumerableCarriers.mem_words (codedCarrier C) n

theorem wordCode_mem_numericalWords (C : Object) (w : List (Tuple C.dimension)) (h : w≠[]) :
    wordCode C.dimension w ∈ (numericalWords C).support ↔ ∀ x ∈ w, x ∈ C.support := by
  rw [mem_numericalWords,decode_wordCode _ _ h]
  simp

theorem numericalWords_subset (C : Object) {n : ℕ} (hn : n ∈ (numericalWords C).support) :
    n ∈ wordCodes C.dimension := by
  intro k hk
  obtain ⟨x,_,hx⟩ := (mem_numericalWords C n).mp hn k hk
  exact ⟨x,hx⟩

end CategoricalEssentialIncompleteness.V46.NumericalTuples
