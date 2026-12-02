/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalSyntax

/-! # Terms, equations and finite systems in Kleene's numbering

The length in §45, no. 20, counts occupied prime coordinates. Reading them
in order and re-encoding the result tests whether a number codes a tuple
of positive entities as in §52. Section 56 Df4 tests terms by recursion on
their proper constituents, Df5 tests equations, and Df6 tests nonempty systems.
-/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational
open KleeneSystemCodes

def tupleLength (z : ℕ) : ℕ := Nat.count (fun i => component i z ≠ 0) z

theorem tupleLength_primrec : Primrec tupleLength := by
  let step (z : ℕ) (s : ℕ × ℕ) := s.2 + if component s.1 z ≠ 0 then 1 else 0
  have hocc : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => component p.2.1 p.1 ≠ 0) :=
    (Primrec.eq.comp (component_primrec.comp (Primrec.fst.comp Primrec.snd) Primrec.fst) (Primrec.const 0)).not
  have hs : Primrec₂ step := (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.ite hocc (Primrec.const 1) (Primrec.const 0))).to₂
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 0) hs).of_eq ?_
  intro z
  have hr (k : ℕ) : (Nat.rec 0 (fun i acc => step z (i,acc)) k : ℕ) =
      Nat.count (fun i => component i z ≠ 0) k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.count_succ]
      change step z (k, _) = _
      simp only [step, ih]
  exact hr z

private theorem length_le_code (xs : List ℕ) (i : ℕ) (h : ∀ a ∈ xs, 0 < a) :
    xs.length ≤ primeTupleFrom i xs := by
  induction xs generalizing i with
  | nil => simp
  | cons a rest ih =>
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have ha : 0 < a := h _ (by simp)
    have hpow : 2 ≤ Nat.nth Nat.Prime i ^ a :=
      hp.two_le.trans (le_self_pow₀ hp.one_lt.le (Nat.ne_of_gt ha))
    have hh := ih (i+1) (fun b hb => h b (by simp [hb]))
    have hpositive := primeTupleFrom_positive (i+1) rest
    simp only [List.length_cons, primeTupleFrom]
    calc
      rest.length+1 ≤ 2 * primeTupleFrom (i+1) rest := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hpow

theorem tupleLength_literal (xs : List ℕ) (h : ∀ a ∈ xs, 0 < a) :
    tupleLength (tuple xs) = xs.length := by
  have hlen := length_le_code xs 0 h
  have hit (i : ℕ) : component i (tuple xs) ≠ 0 ↔ i < xs.length := by
    rw [tuple, component_literal]
    by_cases hi : i < xs.length
    · simp [hi, Nat.ne_of_gt (h _ (List.getElem_mem hi))]
    · simp [hi]
  rw [tupleLength,Nat.count_eq_card_filter_range]
  have he : (Finset.range (tuple xs)).filter (fun i => component i (tuple xs) ≠ 0) =
      Finset.range xs.length := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,hit]
    exact ⟨And.right, fun hi => ⟨lt_of_lt_of_le hi hlen,hi⟩⟩
  simp [he]

def entries (z : ℕ) : List ℕ := (List.range (tupleLength z)).map (fun i => component i z)

theorem entries_primrec : Primrec entries :=
  Primrec.list_map (Primrec.list_range.comp tupleLength_primrec) component_primrec.swap

theorem entries_literal (xs : List ℕ) (h : ∀ a ∈ xs, 0 < a) : entries (tuple xs) = xs := by
  apply List.ext_getElem
  · simp [entries,tupleLength_literal _ h]
  · intro i _ hi
    simp [entries, tuple, component_literal, List.getElem?_eq_getElem hi]

def symbolTest (base tag raw : ℕ) : Prop :=
  ∃ i ≤ raw, indexedSymbol base tag i = raw

theorem symbolTest_primrec (base tag : ℕ) : PrimrecPred (symbolTest base tag) := by
  have hr : PrimrecRel (fun i raw => indexedSymbol base tag i = raw) :=
    Primrec.eq.comp ((indexedSymbol_primrec base tag).comp Primrec.fst) Primrec.snd
  exact (hr.exists_lt.comp Primrec.succ Primrec.id).of_eq fun _ => by simp [symbolTest]

theorem symbolTest_indexed (base tag i : ℕ) : symbolTest base tag (indexedSymbol base tag i) :=
  ⟨i, indexedSymbol_lower base tag i, rfl⟩

def trueEntry (earlier : List Bool) (i : ℕ) : Prop := earlier[i]?.getD false = true

theorem trueEntry_primrec : PrimrecRel trueEntry :=
  Primrec.eq.comp (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const false)) (Primrec.const true)

def termStep (z : ℕ) (earlier : List Bool) : Prop :=
  z = zeroSymbol ∨ symbolTest variableSymbol subscriptSymbol z ∨
    (tuple (entries z) = z ∧
      ((tupleLength z = 2 ∧ component 0 z = successorSymbol ∧ trueEntry earlier (component 1 z)) ∨
       (0 < tupleLength z ∧ symbolTest functionSymbol subscriptSymbol (component 0 z) ∧
         ∀ a ∈ (entries z).tail, trueEntry earlier a)))

theorem termStep_primrec : PrimrecRel termStep := by
  let Z : (ℕ × List Bool) → ℕ := Prod.fst
  have hz : Primrec Z := Primrec.fst
  have hp (i : ℕ) : Primrec (fun p : ℕ × List Bool => component i (Z p)) :=
    component_primrec.comp (Primrec.const i) hz
  have hlen := tupleLength_primrec.comp hz
  have hs := (Primrec.eq.comp hlen (Primrec.const 2)).and
    ((Primrec.eq.comp (hp 0) (Primrec.const successorSymbol)).and (trueEntry_primrec.comp Primrec.snd (hp 1)))
  have ha : PrimrecRel (fun a (table : List Bool) => trueEntry table a) := trueEntry_primrec.swap
  have hf := (Primrec.nat_lt.comp (Primrec.const 0) hlen).and
    (((symbolTest_primrec functionSymbol subscriptSymbol).comp (hp 0)).and
      (ha.forall_mem_list.comp (Primrec.list_tail.comp (entries_primrec.comp hz)) Primrec.snd))
  exact (Primrec.eq.comp hz (Primrec.const zeroSymbol)).or
    (((symbolTest_primrec variableSymbol subscriptSymbol).comp hz).or
      ((Primrec.eq.comp (tuple_primrec.comp (entries_primrec.comp hz)) hz).and (hs.or hf)))

noncomputable def termDecision (z : ℕ) (earlier : List Bool) : Bool :=
  letI := Classical.propDecidable
  decide (termStep z earlier)

private theorem termDecision_primrec : Primrec₂ termDecision := by
  classical
  exact termStep_primrec.decide

def termTable : ℕ → List Bool
  | 0 => []
  | i+1 => termTable i ++ [termDecision i (termTable i)]

def isTerm (z : ℕ) : Prop := termStep z (termTable z)

private theorem termTable_primrec : Primrec termTable := by
  refine (Primrec.nat_rec₁ (f := fun i table => table ++ [termDecision i table]) []
    (Primrec.list_concat.comp Primrec.snd termDecision_primrec).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [termTable, ih]

theorem isTerm_primrec : PrimrecPred isTerm := termStep_primrec.comp Primrec.id termTable_primrec

def isEquation (z : ℕ) : Prop :=
  z = equation (component 1 z) (component 2 z) ∧ isTerm (component 1 z) ∧ isTerm (component 2 z)

theorem equation_primrec : Primrec₂ equation :=
  (tuple_primrec.comp (Primrec.list_cons.comp (Primrec.const eqSymbol)
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))).to₂

theorem isEquation_primrec : PrimrecPred isEquation := by
  have hc (i : ℕ) := component_primrec.comp (Primrec.const i) Primrec.id
  exact (Primrec.eq.comp Primrec.id (equation_primrec.comp (hc 1) (hc 2))).and
    ((isTerm_primrec.comp (hc 1)).and (isTerm_primrec.comp (hc 2)))

def isSystem (z : ℕ) : Prop :=
  z = tuple (entries z) ∧ entries z ≠ [] ∧ ∀ c ∈ entries z, isEquation c

theorem isSystem_primrec : PrimrecPred isSystem :=
  (Primrec.eq.comp Primrec.id (tuple_primrec.comp entries_primrec)).and
    (((Primrec.eq.comp entries_primrec (Primrec.const [])).not).and
      (isEquation_primrec.forall_mem_list.comp entries_primrec))

def systemMember (z c : ℕ) : Prop := isSystem z ∧ c ∈ entries z

theorem systemMember_primrec : PrimrecRel systemMember :=
  (isSystem_primrec.comp Primrec.fst).and
    (PrimrecRel.exists_mem_list (R := fun a c : ℕ => a = c) Primrec.eq |>.comp
      (entries_primrec.comp Primrec.fst) Primrec.snd |>.of_eq (fun _ => by simp))

end CategoricalEssentialIncompleteness.V46.KleeneEquational
