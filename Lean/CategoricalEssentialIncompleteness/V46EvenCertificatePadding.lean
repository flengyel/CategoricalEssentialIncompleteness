/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneLeastComputation

/-! # Changing the least certificate while preserving the program graph

In the computation predicates of Section 6.1, encode each successful raw certificate q by 2(q+1).
The padded graph has the same input and program index. The first successful
code changes. A fixed pairing with a left projection detecting its first
coordinate distinguishes the two numerical traces.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46.KleeneComputation
namespace CategoricalEssentialIncompleteness.V46.CertificatePadding

def paddedComputation (K : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 3 := .mkSigma
  “e x b. ∃ q < b+1, b = 2*(q+1) ∧ !K.val e x q”

def paddedReader (U : Graph) : Graph := .mkSigma
  “b y. (∃ q < b+1, b = 2*(q+1) ∧ !U.val q y) ∨
    (y = 0 ∧ ∀ q < b+1, b ≠ 2*(q+1))”

section Model
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def pad (q : M) : M := 2*(q+1)

theorem pad_strictMono : StrictMono (pad (M := M)) := by
  intro a b h
  change 2*(a+1) < 2*(b+1)
  exact mul_lt_mul_of_pos_left (add_lt_add_left h 1) (by simp : (0:M)<2)

theorem lt_pad (q : M) : q < pad q := by
  change q < 2*(q+1)
  exact (lt_add_one q).trans_le (le_mul_self_of_pos_left (by simp : (0:M)<2))

theorem paddedComputation_eval (K : 𝚺₀.Semisentence 3) (e x b : M) :
    (paddedComputation K).val.Evalb ![e,x,b] ↔ ∃ q : M, b=pad q ∧ K.val.Evalb ![e,x,q] := by
  have h : (paddedComputation K).val.Evalb ![e,x,b] ↔
    ∃ q < b+1, b=pad q ∧ K.val.Evalb ![e,x,q] := by simp [paddedComputation,pad]
  rw [h]
  constructor
  · rintro ⟨q,_,he,hq⟩
    exact ⟨q,he,hq⟩
  · rintro ⟨q,rfl,hq⟩
    exact ⟨q,(lt_pad q).trans (lt_add_one _),rfl,hq⟩

theorem paddedReader_pad (U : Graph) (q y : M) :
    (paddedReader U).val.Evalb ![pad q,y] ↔ U.val.Evalb ![q,y] := by
  have h : (paddedReader U).val.Evalb ![pad q,y] ↔
      (∃ r < pad q+1, pad q=pad r ∧ U.val.Evalb ![r,y]) ∨
      (y=0 ∧ ∀ r < pad q+1, pad q≠pad r) := by simp [paddedReader,pad]
  rw [h]
  have hbound := (lt_pad q).trans (lt_add_one _)
  constructor
  · rintro (⟨r,_,he,hr⟩ | ⟨_,hbad⟩)
    · exact pad_strictMono.injective he ▸ hr
    · exact False.elim (hbad q hbound rfl)
  · exact fun hu => Or.inl ⟨q,hbound,rfl,hu⟩

theorem paddedReader_outside (U : Graph) (b y : M) (hb : ∀ q : M, b≠pad q) :
    (paddedReader U).val.Evalb ![b,y] ↔ y=0 := by
  have h : (paddedReader U).val.Evalb ![b,y] ↔
      (∃ r < b+1, b=pad r ∧ U.val.Evalb ![r,y]) ∨
      (y=0 ∧ ∀ r < b+1, b≠pad r) := by simp [paddedReader,pad]
  rw [h]
  exact ⟨fun h => h.elim (fun ⟨r,_,he,_⟩ => False.elim (hb r he)) And.left,
    fun he => Or.inr ⟨he,fun r _ => hb r⟩⟩

theorem paddedReader_total (U : Graph) (hu : ∀ q : M, ∃! y : M, U.val.Evalb ![q,y])
    (b : M) : ∃! y : M, (paddedReader U).val.Evalb ![b,y] := by
  classical
  by_cases h : ∃ q : M, b=pad q
  · obtain ⟨q,rfl⟩ := h
    simpa only [paddedReader_pad] using hu q
  · have outside : ∀ q : M, b≠pad q := fun q he => h ⟨q,he⟩
    exact ⟨0,(paddedReader_outside U b 0 outside).mpr rfl,
      fun y hy => (paddedReader_outside U b y outside).mp hy⟩

theorem padded_least (K : 𝚺₀.Semisentence 3) (e x b : M) :
    (least (paddedComputation K)).val.Evalb ![e,x,b] ↔
      ∃ q : M, b=pad q ∧ (least K).val.Evalb ![e,x,q] := by
  rw [least_eval]
  constructor
  · rintro ⟨hb,hfirst⟩
    obtain ⟨q,rfl,hq⟩ := (paddedComputation_eval K _ _ _).mp hb
    refine ⟨q,rfl,(least_eval K _ _ _).mpr ⟨hq,?_⟩⟩
    intro r hr hk
    exact hfirst (pad r) (pad_strictMono hr)
      ((paddedComputation_eval K e x _).mpr ⟨r,rfl,hk⟩)
  · rintro ⟨q,rfl,hq⟩
    obtain ⟨hq,hfirst⟩ := (least_eval K _ _ _).mp hq
    refine ⟨(paddedComputation_eval K e x _).mpr ⟨q,rfl,hq⟩,?_⟩
    intro r hr hk
    obtain ⟨s,rfl,hs⟩ := (paddedComputation_eval K e x r).mp hk
    exact hfirst s (pad_strictMono.lt_iff_lt.mp hr) hs

theorem padded_trace (K : 𝚺₀.Semisentence 3) (U : Graph) (e x b y : M) :
    (trace (paddedComputation K) (paddedReader U)).val.Evalb ![e,x,b,y] ↔
      ∃ q : M, b=pad q ∧ (trace K U).val.Evalb ![e,x,q,y] := by
  rw [trace_eval,padded_least]
  constructor
  · rintro ⟨⟨q,rfl,hq⟩,hy⟩
    exact ⟨q,rfl,(trace_eval K U _ _ _ _).mpr ⟨hq,(paddedReader_pad U q y).mp hy⟩⟩
  · rintro ⟨q,rfl,hq⟩
    obtain ⟨hq,hy⟩ := (trace_eval K U _ _ _ _).mp hq
    exact ⟨⟨q,rfl,hq⟩,(paddedReader_pad U q y).mpr hy⟩

theorem same_graph (K : 𝚺₀.Semisentence 3) (U : Graph) (e x y : M) :
    (graph (paddedComputation K) (paddedReader U)).val.Evalb ![e,x,y] ↔
      (graph K U).val.Evalb ![e,x,y] := by
  simp only [graph_eval,padded_trace]
  constructor
  · rintro ⟨_,q,rfl,hy⟩
    exact ⟨q,hy⟩
  · rintro ⟨q,hy⟩
    exact ⟨pad q,q,rfl,hy⟩

theorem trace_codes_differ (K : 𝚺₀.Semisentence 3) (U : Graph) (e x q y : M)
    (h : (trace K U).val.Evalb ![e,x,q,y]) (pair : M → M → M) (fst : M → M)
    (hfst : ∀ a b, fst (pair a b)=a) :
    (trace (paddedComputation K) (paddedReader U)).val.Evalb ![e,x,pad q,y] ∧
      pair q y ≠ pair (pad q) y := by
  refine ⟨(padded_trace K U _ _ _ _).mpr ⟨q,rfl,h⟩,?_⟩
  intro he
  have eq := congrArg fst he
  rw [hfst,hfst] at eq
  exact (lt_pad q).ne eq

end Model

def graphEquality (K : 𝚺₀.Semisentence 3) (U : Graph) : ArithmeticSentence :=
  let G := graph K U
  let H := graph (paddedComputation K) (paddedReader U)
  “∀ e x y, !H.val e x y ↔ !G.val e x y”

theorem graphEquality_PA (K : 𝚺₀.Semisentence 3) (U : Graph) : 𝗣𝗔 ⊢ graphEquality K U := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,graphEquality,-graph_eval] using same_graph K U (M := M)

end CategoricalEssentialIncompleteness.V46.CertificatePadding
