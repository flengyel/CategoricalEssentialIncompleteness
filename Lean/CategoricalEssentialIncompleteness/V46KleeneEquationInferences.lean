/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationSubstitution

/-! # The two immediate inferences of Kleene's equational calculus

Section 56 Df9 permits universal instantiation of a variable by a numeral.
Df10 applies a derived numerical function equation to occurrences on the
right of a closed equation. Its auxiliary term has Gödel number less than
the closed premise and uses the variable with code 25.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational

theorem exists_bounded_primrec {α : Type} [Primcodable α] {bound : α → ℕ} {P : α → ℕ → Prop}
    (hb : Primrec bound) (hp : PrimrecRel P) : PrimrecPred (fun a => ∃ i < bound a, P a i) :=
  (hp.swap.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun _ => by simp

theorem forall_bounded_primrec {α : Type} [Primcodable α] {bound : α → ℕ} {P : α → ℕ → Prop}
    (hb : Primrec bound) (hp : PrimrecRel P) : PrimrecPred (fun a => ∀ i < bound a, P a i) :=
  (hp.swap.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun _ => by simp

theorem substitution_primrec {α : Type} [Primcodable α] {x t e : α → ℕ}
    (hx : Primrec x) (ht : Primrec t) (he : Primrec e) : Primrec (fun a => substitute (x a) (t a) (e a)) :=
  substitute_primrec.comp ((hx.pair ht).pair he)

def unaryInference (c d : ℕ) : Prop := isEquation d ∧
  ∃ x < d, ∃ n < c, containsVariable d x ∧ isNumeral n ∧ c = substitute x n d

theorem unaryInference_primrec : PrimrecRel unaryInference := by
  apply (isEquation_primrec.comp Primrec.snd).and
  apply exists_bounded_primrec Primrec.snd
  apply exists_bounded_primrec (Primrec.fst.comp Primrec.fst)
  let D : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun p => p.1.1.2
  let C : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun p => p.1.1.1
  have hd : Primrec D := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec C := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hx := Primrec.snd.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ))
  exact (containsVariable_primrec.comp hd hx).and
    (((symbolTest_primrec zeroSymbol successorSymbol).comp Primrec.snd).and
      (Primrec.eq.comp hc (substitution_primrec hx Primrec.snd hd)))

def closedEquation (d : ℕ) : Prop := isEquation d ∧ ∀ i < d, ¬ containsVariable d i

theorem closedEquation_primrec : PrimrecPred closedEquation :=
  isEquation_primrec.and (forall_bounded_primrec Primrec.id containsVariable_primrec.not)

def numericalEquation (e : ℕ) : Prop :=
  let l := component 1 e
  isEquation e ∧ 0 < tupleLength l ∧ l = tuple (entries l) ∧
    symbolTest functionSymbol subscriptSymbol (component 0 l) ∧
    (∀ n ∈ (entries l).tail, isNumeral n) ∧ isNumeral (component 2 e)

theorem numericalEquation_primrec : PrimrecPred numericalEquation := by
  have hl := component_primrec.comp (Primrec.const 1) Primrec.id
  have hn : PrimrecPred isNumeral := symbolTest_primrec zeroSymbol successorSymbol
  exact isEquation_primrec.and ((Primrec.nat_lt.comp (Primrec.const 0) (tupleLength_primrec.comp hl)).and
    ((Primrec.eq.comp hl (tuple_primrec.comp (entries_primrec.comp hl))).and
      (((symbolTest_primrec functionSymbol subscriptSymbol).comp (component_primrec.comp (Primrec.const 0) hl)).and
        ((hn.forall_mem_list.comp (Primrec.list_tail.comp (entries_primrec.comp hl))).and
          (hn.comp (component_primrec.comp (Primrec.const 2) Primrec.id))))))

def binaryInference (c d e : ℕ) : Prop :=
  numericalEquation e ∧ closedEquation d ∧ c = equation (component 1 d) (component 2 c) ∧
    ∃ u < d, isTerm u ∧ containsVariable u variableSymbol ∧
      substitute variableSymbol (component 1 e) u = component 2 d ∧
      substitute variableSymbol (component 2 e) u = component 2 c

theorem binaryInference_primrec : PrimrecPred
    (fun p : ℕ × ℕ × ℕ => binaryInference p.1 p.2.1 p.2.2) := by
  have cd (i : ℕ) {α : Type} [Primcodable α] {g : α → ℕ} (h : Primrec g) :
      Primrec (fun a => component i (g a)) := component_primrec.comp (Primrec.const i) h
  have hd := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  have he := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  apply (numericalEquation_primrec.comp he).and
  apply (closedEquation_primrec.comp hd).and
  apply (Primrec.eq.comp Primrec.fst (equation_primrec.comp (cd 1 hd) (cd 2 Primrec.fst))).and
  apply exists_bounded_primrec hd
  have hd' := hd.comp (Primrec.fst (β := ℕ))
  have he' := he.comp (Primrec.fst (β := ℕ))
  have hc' := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
  exact (isTerm_primrec.comp Primrec.snd).and ((containsVariable_primrec.comp Primrec.snd (Primrec.const _)).and
    ((Primrec.eq.comp (substitution_primrec (Primrec.const _) (cd 1 he') Primrec.snd) (cd 2 hd')).and
      (Primrec.eq.comp (substitution_primrec (Primrec.const _) (cd 2 he') Primrec.snd) (cd 2 hc'))))

end CategoricalEssentialIncompleteness.V46.KleeneEquational
