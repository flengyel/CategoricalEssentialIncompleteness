/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneInitialDeductions

/-! # Substitution in equational terms and equations

Kleene's §56 Df7 substitutes a term for a variable. On a compound code
it preserves the leading symbol and acts on each other constituent.
Df8 tests occurrence of a variable by replacing it with zero.
-/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational

def previousSubstitution (table : List ℕ) (a : ℕ) : ℕ := table[a]?.getD 0

theorem previousSubstitution_primrec : Primrec₂ previousSubstitution :=
  (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0)).to₂

def substitutedCompound (table : List ℕ) (e : ℕ) : ℕ :=
  tuple (component 0 e :: (entries e).tail.map (previousSubstitution table))

theorem substitutedCompound_primrec : Primrec₂ substitutedCompound := by
  have h := Primrec.list_map (Primrec.list_tail.comp (entries_primrec.comp (@Primrec.snd (List ℕ) ℕ _ _)))
    (previousSubstitution_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (tuple_primrec.comp (Primrec.list_cons.comp (component_primrec.comp (Primrec.const 0) Primrec.snd) h)).to₂

open scoped Classical

def substitutionStep (x t e : ℕ) (table : List ℕ) : ℕ :=
  if e=x then t else if e=zeroSymbol ∨ symbolTest variableSymbol subscriptSymbol e then e
    else substitutedCompound table e

theorem substitutionStep_primrec : Primrec
    (fun p : (ℕ × ℕ) × (ℕ × List ℕ) => substitutionStep p.1.1 p.1.2 p.2.1 p.2.2) := by
  have he := Primrec.fst.comp (Primrec.snd (α := ℕ × ℕ) (β := ℕ × List ℕ))
  have hx := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ × List ℕ))
  exact Primrec.ite (Primrec.eq.comp he hx) (Primrec.snd.comp Primrec.fst)
    (Primrec.ite ((Primrec.eq.comp he (Primrec.const zeroSymbol)).or
      ((symbolTest_primrec variableSymbol subscriptSymbol).comp he)) he
      (substitutedCompound_primrec.comp (Primrec.snd.comp Primrec.snd) he))

def substitutionTable (x t : ℕ) : ℕ → List ℕ
  | 0 => []
  | e+1 => substitutionTable x t e ++ [substitutionStep x t e (substitutionTable x t e)]

def substitute (x t e : ℕ) : ℕ := substitutionStep x t e (substitutionTable x t e)

private theorem substitutionTable_primrec : Primrec₂ (fun p : ℕ × ℕ => substitutionTable p.1 p.2) := by
  let step (p : ℕ × ℕ) (a : ℕ × List ℕ) := a.2 ++ [substitutionStep p.1 p.2 a.1 a.2]
  have hs : Primrec₂ step := (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd) substitutionStep_primrec).to₂
  refine (Primrec.nat_rec (Primrec.const []) hs).of_eq ?_
  intro p n
  induction n with
  | zero => rfl
  | succ n ih => simp [substitutionTable, step, ih]

theorem substitute_primrec : Primrec (fun p : (ℕ × ℕ) × ℕ => substitute p.1.1 p.1.2 p.2) :=
  substitutionStep_primrec.comp (Primrec.fst.pair (Primrec.snd.pair substitutionTable_primrec))

@[simp] theorem substitutionTable_length (x t e : ℕ) : (substitutionTable x t e).length = e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [substitutionTable,ih]

theorem previousSubstitution_lt (x t e a : ℕ) (ha : a < e) :
    previousSubstitution (substitutionTable x t e) a = substitute x t a := by
  induction e with
  | zero => omega
  | succ n ih =>
    by_cases han : a < n
    · simpa [previousSubstitution,substitutionTable,
        List.getElem?_append_left (l₁ := substitutionTable x t n) (by simpa using han)] using ih han
    · obtain rfl : a=n := by omega
      simp [previousSubstitution,substitutionTable,substitute]

theorem substitute_variable_self (x t : ℕ) : substitute x t x = t := by simp [substitute,substitutionStep]

theorem substitute_atom (x t e : ℕ) (hx : e ≠ x)
    (ha : e = zeroSymbol ∨ symbolTest variableSymbol subscriptSymbol e) : substitute x t e = e := by
  simp [substitute,substitutionStep,hx,ha]

theorem substitute_compound (x t tag : ℕ) (args : List ℕ)
    (hp : ∀ a ∈ tag :: args, 0 < a) (hne : tuple (tag :: args) ≠ x)
    (hn : ¬ (tuple (tag :: args) = zeroSymbol ∨ symbolTest variableSymbol subscriptSymbol (tuple (tag :: args)))) :
    substitute x t (tuple (tag :: args)) = tuple (tag :: args.map (substitute x t)) := by
  let z := tuple (tag :: args)
  have he : entries z = tag :: args := entries_literal _ hp
  have hc : component 0 z = tag := by simp [z,tuple,component_literal]
  change substitutionStep x t z (substitutionTable x t z) = _
  rw [substitutionStep, ite_eq_right hne, ite_eq_right hn]
  simp only [substitutedCompound, hc, he, List.tail_cons]
  apply congrArg tuple
  apply congrArg (tag :: ·)
  apply List.map_congr_left
  intro a ha
  exact previousSubstitution_lt x t z a (constituent_lt _ _ (List.mem_cons_of_mem _ ha))

def substitution (d e t x : ℕ) : Prop :=
  isTerm t ∧ symbolTest variableSymbol subscriptSymbol x ∧ (isTerm e ∨ isEquation e) ∧ d = substitute x t e

def containsVariable (e x : ℕ) : Prop :=
  symbolTest variableSymbol subscriptSymbol x ∧ (isTerm e ∨ isEquation e) ∧ substitute x zeroSymbol e ≠ e

theorem containsVariable_primrec : PrimrecRel containsVariable := by
  have hsub := substitute_primrec.comp ((Primrec.snd.pair (Primrec.const zeroSymbol)).pair Primrec.fst)
  exact ((symbolTest_primrec variableSymbol subscriptSymbol).comp Primrec.snd).and
    (((isTerm_primrec.comp Primrec.fst).or (isEquation_primrec.comp Primrec.fst)).and
      (Primrec.eq.comp hsub Primrec.fst).not)

end CategoricalEssentialIncompleteness.V46.KleeneEquational
