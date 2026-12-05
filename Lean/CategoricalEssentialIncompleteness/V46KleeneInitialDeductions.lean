/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationSystems
public import CategoricalEssentialIncompleteness.V46PrimitiveRecursiveTags

/-! # Initial deductions in Kleene's equational calculus

The initial clause of §56 Df12 takes an equation belonging to a system and
forms the singleton tuple consisting of that equation. Df13 uses the left
side of the last equation in the system to obtain its principal function
letter. A closed system asserting one numerical fact admits such a deduction
for that input, and Df15 returns exactly its stated output.
-/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational
open KleeneSystemCodes

@[simp] theorem termTable_length (z : ℕ) : (termTable z).length = z := by
  induction z with
  | zero => rfl
  | succ n ih => simp [termTable, ih]

theorem trueEntry_iff (z i : ℕ) (hi : i < z) : trueEntry (termTable z) i ↔ isTerm i := by
  induction z with
  | zero => omega
  | succ n ih =>
    by_cases hin : i < n
    · simpa [trueEntry,termTable,List.getElem?_append_left (l₁ := termTable n) (by simpa using hin)] using ih hin
    · obtain rfl : i = n := by omega
      classical
      simp [trueEntry, termTable, termDecision, isTerm]

theorem constituent_lt (xs : List ℕ) (a : ℕ) (ha : a ∈ xs) : a < tuple xs := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ha
  have hc : component i (tuple xs) = a := by simp [tuple, component_literal, hi, he]
  have hn := primeTupleFrom_positive 0 xs
  rw [←hc]
  exact Nat.lt_of_le_of_lt Nat.factorization_le_padicValNat (Nat.padicValNat_lt_self (Nat.ne_of_gt hn))

theorem isTerm_zero : isTerm zeroSymbol := Or.inl rfl

theorem isTerm_variableLetter (i : ℕ) : isTerm (variableLetter i) :=
  Or.inr (Or.inl (symbolTest_indexed _ _ _))

theorem isTerm_successor (a : ℕ) (ha : 0 < a) (ht : isTerm a) :
    isTerm (fixedPair successorSymbol a) := by
  let xs := [successorSymbol,a]
  have hpos : ∀ k ∈ xs, 0 < k := by simp [xs,ha]
  have he := entries_literal xs hpos
  have hl := tupleLength_literal xs hpos
  refine Or.inr (Or.inr ⟨by simpa only [fixedPair] using congrArg tuple he, Or.inl ⟨hl,?_,?_⟩⟩)
  · simp [fixedPair,tuple,component_literal]
  · have i := constituent_lt xs a (by simp [xs])
    apply (trueEntry_iff _ _ ?_).mpr
    · simpa [fixedPair,tuple,component_literal] using ht
    · simpa [fixedPair,tuple,component_literal,xs] using i

theorem numeral_positive (n : ℕ) : 0 < numeral n := by
  cases n with
  | zero => decide
  | succ n => exact primeTupleFrom_positive 0 _

theorem isTerm_numeral (n : ℕ) : isTerm (numeral n) := by
  induction n with
  | zero => exact isTerm_zero
  | succ n ih => exact isTerm_successor _ (numeral_positive n) ih

theorem isTerm_application (i : ℕ) (args : List ℕ) (ha : ∀ a ∈ args, 0 < a ∧ isTerm a) :
    isTerm (applyFunction (functionLetter i) args) := by
  let f := functionLetter i
  let z := applyFunction f args
  have hf : 0 < f := by
    cases i with
    | zero => decide
    | succ i => exact primeTupleFrom_positive _ _
  have hp : ∀ a ∈ f :: args, 0 < a := by simpa using And.intro hf (fun a h => (ha a h).1)
  have he : entries z = f :: args := entries_literal _ hp
  have hc : component 0 z = f := by simp [z,applyFunction,tuple,component_literal]
  change isTerm z
  refine Or.inr (Or.inr ⟨congrArg tuple he, Or.inr ⟨?_, ?_, ?_⟩⟩)
  · have hh : tupleLength z = (f :: args).length := tupleLength_literal _ hp
    rw [hh]
    exact Nat.zero_lt_succ _
  · rw [hc]
    exact symbolTest_indexed functionSymbol subscriptSymbol i
  · intro a h
    have hm : a ∈ args := by simpa only [he,List.tail_cons] using h
    exact (trueEntry_iff z a (constituent_lt _ _ (List.mem_cons_of_mem _ hm))).mpr (ha _ hm).2

theorem equation_iff (a b : ℕ) : isEquation (equation a b) ↔ isTerm a ∧ isTerm b := by
  simp [isEquation,equation,fixedTriple,tuple,component_literal]

theorem system_iff (eqs : List ℕ) (hp : ∀ c ∈ eqs, 0 < c) :
    isSystem (tuple eqs) ↔ eqs ≠ [] ∧ ∀ c ∈ eqs, isEquation c := by simp [isSystem, entries_literal _ hp]

def initialDeduction (z w : ℕ) : Prop :=
  isSystem z ∧ ∃ c ∈ entries z, w = tuple [c]

theorem initialDeduction_primrec : PrimrecRel initialDeduction := by
  have hsing : Primrec fun c : ℕ => tuple [c] :=
    tuple_primrec.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))
  have h : PrimrecRel (fun c w : ℕ => w = tuple [c]) := Primrec.eq.comp Primrec.snd (hsing.comp Primrec.fst)
  exact (isSystem_primrec.comp Primrec.fst).and (h.exists_mem_list.comp (entries_primrec.comp Primrec.fst) Primrec.snd)

def principal (z : ℕ) : ℕ := component 0 (component 1 (component (tupleLength z - 1) z))

def outputConclusion (z x w : ℕ) : Prop :=
  symbolTest functionSymbol subscriptSymbol (principal z) ∧
    component 0 w = equation (applyFunction (principal z) [numeral x]) (component 2 (component 0 w)) ∧
    isNumeral (component 2 (component 0 w))

theorem principal_primrec : Primrec principal := by
  have hl := Primrec.nat_sub.comp tupleLength_primrec (Primrec.const 1)
  exact component_primrec.comp (Primrec.const 0) (component_primrec.comp (Primrec.const 1)
    (component_primrec.comp hl Primrec.id))

theorem outputConclusion_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ => outputConclusion p.1 p.2.1 p.2.2) := by
  let X : (ℕ × ℕ × ℕ) → ℕ := fun p => p.2.1
  let W : (ℕ × ℕ × ℕ) → ℕ := fun p => p.2.2
  have hx : Primrec X := Primrec.fst.comp Primrec.snd
  have hw : Primrec W := Primrec.snd.comp Primrec.snd
  have hf := principal_primrec.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
  have hc := component_primrec.comp (Primrec.const 0) hw
  have hr := component_primrec.comp (Primrec.const 2) hc
  have harg := (indexedSymbol_primrec zeroSymbol successorSymbol).comp hx
  have hleft := pair_primrec.comp hf harg
  exact ((symbolTest_primrec functionSymbol subscriptSymbol).comp hf).and
    ((Primrec.eq.comp hc (equation_primrec.comp hleft hr)).and
      ((symbolTest_primrec zeroSymbol successorSymbol).comp hr))

theorem initialFact (x y : ℕ) : initialDeduction (singletonFact x y) (singletonFact x y) ∧
    outputConclusion (singletonFact x y) x (singletonFact x y) ∧
    rawOutput (singletonFact x y) = y := by
  let c := factEquation x y
  have hc : 0 < c := primeTupleFrom_positive _ _
  have hp (v : ℕ) : v ∈ [c] → 0 < v := by simpa using (fun h : v = c => h ▸ hc)
  have hentries : entries (singletonFact x y) = [c] := entries_literal [c] hp
  have hlen : tupleLength (singletonFact x y) = 1 := tupleLength_literal [c] hp
  have heq : isEquation c := (equation_iff _ _).mpr ⟨isTerm_application 0 [numeral x]
    (by simpa using And.intro (numeral_positive x) (isTerm_numeral x)), isTerm_numeral y⟩
  have hsys : isSystem (singletonFact x y) := (system_iff [c] hp).mpr (by simp [heq])
  refine ⟨⟨hsys, c, by simp [hentries], rfl⟩, ?_, fact_output x y⟩
  have hprincipal : principal (singletonFact x y) = functionSymbol := by
    rw [principal, hlen]
    simp [singletonFact, factEquation, equation, fixedTriple, applyFunction, tuple, component_literal]
  have hletter := symbolTest_indexed functionSymbol subscriptSymbol 0
  change symbolTest functionSymbol subscriptSymbol functionSymbol at hletter
  simp only [outputConclusion, hprincipal, hletter, true_and]
  constructor
  · simp [singletonFact,factEquation,equation,fixedTriple,tuple,component_literal]
  · simpa [singletonFact,factEquation,equation,fixedTriple,tuple,component_literal,isNumeral] using
      (show ∃ n ≤ numeral y, numeral n = numeral y from ⟨y, indexedSymbol_lower _ _ _, rfl⟩)

end CategoricalEssentialIncompleteness.V46.KleeneEquational
