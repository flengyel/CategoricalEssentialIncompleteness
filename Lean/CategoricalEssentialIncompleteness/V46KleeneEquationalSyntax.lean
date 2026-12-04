/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalTuples

/-! # Tuples, numerals and conclusion equations in Kleene's equational calculus

In Kleene's §56, equality, successor, zero, the first variable, the subscript
symbol and the first function letter have codes 15, 21, 23, 25, 27 and 29.
An application and an equation are prime-power tuples in the displayed
order of their constituents. Section 56 Df15 obtains the numeral on the
right of the conclusion from the sequence of projections 0, 2.
-/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational
open KleeneSystemCodes

def tuple (xs : List ℕ) : ℕ := primeTupleFrom 0 xs

private def appendComponent (s : ℕ × ℕ) (a : ℕ) : ℕ × ℕ :=
  (s.1+1, s.2 * (Nat.nth Nat.Prime s.1)^a)

private theorem tuple_fold (xs : List ℕ) (i b : ℕ) :
    (xs.foldl appendComponent (i,b)).2 = b * primeTupleFrom i xs := by
  induction xs generalizing i b with
  | nil => simp [primeTupleFrom]
  | cons a rest ih =>
    simp only [List.foldl_cons, appendComponent, ih, primeTupleFrom, Nat.mul_assoc]

theorem tuple_primrec : Primrec tuple := by
  have hstep : Primrec₂ appendComponent :=
    ((Primrec.succ.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
        (power_primrec.comp (nthPrime_primrec.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))).to₂
  have h := Primrec.list_foldl (f := fun xs : List ℕ => xs) (g := fun _ => (0,1))
    (h := fun _ z => appendComponent z.1 z.2) Primrec.id (Primrec.const _) ((hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
  exact (Primrec.snd.comp h).of_eq fun xs => by simp [tuple,tuple_fold]

abbrev eqSymbol : ℕ := 15
abbrev zeroSymbol : ℕ := 23
abbrev successorSymbol : ℕ := 21
abbrev variableSymbol : ℕ := 25
abbrev subscriptSymbol : ℕ := 27
abbrev functionSymbol : ℕ := 29

def fixedPair (a b : ℕ) : ℕ := tuple [a,b]

def fixedTriple (a b c : ℕ) : ℕ := tuple [a,b,c]

theorem pair_primrec : Primrec₂ fixedPair :=
  (tuple_primrec.comp (Primrec.list_cons.comp Primrec.fst
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to₂

def indexedSymbol (base tag : ℕ) : ℕ → ℕ :=
  Nat.rec base fun _ previous => fixedPair tag previous

def numeral : ℕ → ℕ := indexedSymbol zeroSymbol successorSymbol
def variableLetter : ℕ → ℕ := indexedSymbol variableSymbol subscriptSymbol
def functionLetter : ℕ → ℕ := indexedSymbol functionSymbol subscriptSymbol

theorem indexedSymbol_primrec (base tag : ℕ) : Primrec (indexedSymbol base tag) :=
  Primrec.nat_rec₁ base (pair_primrec.comp (Primrec.const tag) Primrec.snd).to₂

theorem fixedPair_value (a b : ℕ) : fixedPair a b = 2^a * 3^b := by
  simp [fixedPair,tuple,primeTupleFrom]

theorem indexedSymbol_increasing (base tag : ℕ) :
    StrictMono (indexedSymbol base tag) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [show indexedSymbol base tag (n+1) = fixedPair tag (indexedSymbol base tag n) by rfl, fixedPair_value]
  have h := Nat.lt_pow_self (n := indexedSymbol base tag n) (a := 3) (by decide)
  exact h.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem indexedSymbol_lower (base tag n : ℕ) : n ≤ indexedSymbol base tag n :=
  (indexedSymbol_increasing base tag).id_le n

def inverseNumeral (c : ℕ) : ℕ :=
  let n := Nat.findGreatest (fun i => numeral i = c) c
  if numeral n = c then n else c

def isNumeral (c : ℕ) : Prop := ∃ i ≤ c, numeral i = c

theorem inverseNumeral_primrec : Primrec inverseNumeral := by
  have hn := indexedSymbol_primrec zeroSymbol successorSymbol
  have hf : Primrec (fun c => Nat.findGreatest (fun i => numeral i = c) c) :=
    Primrec.nat_findGreatest Primrec.id (Primrec.eq.comp (hn.comp Primrec.snd) Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp (hn.comp hf) Primrec.id) hf Primrec.id

@[simp] theorem inverseNumeral_numeral (n : ℕ) : inverseNumeral (numeral n) = n := by
  have he : Nat.findGreatest (fun i => numeral i = numeral n) (numeral n) = n := by
    apply Nat.findGreatest_eq_iff.mpr
    exact ⟨indexedSymbol_lower _ _ _, fun _ => rfl, fun _ h _ h' =>
      (ne_of_gt h) ((indexedSymbol_increasing zeroSymbol successorSymbol).injective h')⟩
  simp [inverseNumeral, he]

theorem inverseNumeral_default (c : ℕ) (hc : ¬ isNumeral c) : inverseNumeral c = c := by
  unfold inverseNumeral
  exact ite_eq_right (fun h => hc ⟨_,Nat.findGreatest_le _,h⟩)

def equation (left right : ℕ) : ℕ := fixedTriple eqSymbol left right

def applyFunction (f : ℕ) (arguments : List ℕ) : ℕ := tuple (f :: arguments)

def rawOutput (proof : ℕ) : ℕ := inverseNumeral (component 2 (component 0 proof))

theorem rawOutput_primrec : Primrec rawOutput :=
  inverseNumeral_primrec.comp (component_primrec.comp (Primrec.const 2)
    (component_primrec.comp (Primrec.const 0) Primrec.id))

/-- Df12 places the conclusion first in a one-, two-, or three-component
derivation. Df15 reads its right-hand numeral independently of its premises. -/
theorem rawOutput_conclusion (left n : ℕ) (premises : List ℕ) :
    rawOutput (tuple (equation left (numeral n) :: premises)) = n := by
  simp [rawOutput, equation, fixedTriple, tuple, component_literal]

/-- The system whose only equation is `f(x)=y` for the indicated *numeral*
input and output is a literal instance of the axiom clause in Df12. -/
def factEquation (x y : ℕ) : ℕ := equation (applyFunction functionSymbol [numeral x]) (numeral y)

def singletonFact (x y : ℕ) : ℕ := tuple [factEquation x y]

@[simp] theorem fact_output (x y : ℕ) : rawOutput (singletonFact x y) = y :=
  rawOutput_conclusion _ _ []

end CategoricalEssentialIncompleteness.V46.KleeneEquational
