/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationTreeTraversal
public import CategoricalEssentialIncompleteness.V46SyntacticSyntaxParser
public import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-! # The graph of the ordered traversal in models of PA

The recursion on a node number retains the traversal for every smaller
number in a table. Each child lookup reads its own earlier entry. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open TupleCoding SyntacticSyntax.Words
open scoped Classical

/-- Expressions for one step of the traversal, in a history vector and
a node number. The first and second projections use exponential pairing. -/
inductive Expression where
  | history | input | number (n : ℕ)
  | previous (a : Expression) | first (a : Expression) | second (a : Expression)
  | entry (a i : Expression) | append (a b : Expression) | snoc (a b : Expression)
  | ifEqual (a b yes no : Expression)

def Expression.graph : Expression → 𝚺₁.Semisentence 3
  | .history => .mkSigma “o w d. o = w”
  | .input => .mkSigma “o w d. o = d”
  | .number n => .mkSigma “o w d. o = !!(FiniteSigmaOne.numeralTerm n)”
  | .previous a => let A := a.graph
    .mkSigma “o w d. ∃ x, !A.val x w d ∧ !subDef.val o x 1”
  | .first a => let A := a.graph; let P := ExponentialPairing.firstGraph
    .mkSigma “o w d. ∃ x, !A.val x w d ∧ !P.val x o”
  | .second a => let A := a.graph; let P := ExponentialPairing.secondGraph
    .mkSigma “o w d. ∃ x, !A.val x w d ∧ !P.val x o”
  | .entry a b => let A := a.graph; let B := b.graph
    .mkSigma “o w d. ∃ x y, !A.val x w d ∧ !B.val y w d ∧ !nthDef.val o x y”
  | .append a b => let A := a.graph; let B := b.graph
    .mkSigma “o w d. ∃ x y, !A.val x w d ∧ !B.val y w d ∧ !appendDef.val o x y”
  | .snoc a b => let A := a.graph; let B := b.graph
    .mkSigma “o w d. ∃ x y, !A.val x w d ∧ !B.val y w d ∧ !concatDef.val o x y”
  | .ifEqual a b yes no => let A := a.graph; let B := b.graph; let Y := yes.graph; let N := no.graph
    .mkSigma “o w d. ∃ x y, !A.val x w d ∧ !B.val y w d ∧
      ((x = y ∧ !Y.val o w d) ∨ (x ≠ y ∧ !N.val o w d))”

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def Expression.eval : Expression → M → M → M
  | .history,w,_ => w
  | .input,_,d => d
  | .number n,_,_ => ORingStructure.numeral n
  | .previous a,w,d => a.eval w d - 1
  | .first a,w,d => (Pairing.exponential.split (a.eval w d)).1
  | .second a,w,d => (Pairing.exponential.split (a.eval w d)).2
  | .entry a b,w,d => nth (a.eval w d) (b.eval w d)
  | .append a b,w,d => SyntacticSyntax.Words.append (a.eval w d) (b.eval w d)
  | .snoc a b,w,d => concat (a.eval w d) (b.eval w d)
  | .ifEqual a b yes no,w,d => if a.eval w d = b.eval w d then yes.eval w d else no.eval w d

theorem Expression.graph_eval (e : Expression) (o w d : M) :
    e.graph.val.Evalb ![o,w,d] ↔ o = e.eval w d := by
  induction e generalizing o with
  | history => simp [graph,eval]
  | input => simp [graph,eval]
  | number n => simp [graph,eval,FiniteSigmaOne.numeralTerm]
  | previous a ih => simp [graph,eval,ih,sub_defined.iff]
  | first a ih =>
    simp [graph,eval,ih]
    constructor
    · rintro ⟨v,h⟩
      rw [h,show (ExponentialPairing.code o v) = Pairing.exponential.join o v by rfl,Pairing.split_join]
    · intro h
      refine ⟨(Pairing.exponential.split (a.eval w d)).2,?_⟩
      rw [h]
      exact (Pairing.join_split .exponential _).symm
  | second a ih =>
    simp [graph,eval,ih]
    constructor
    · rintro ⟨v,h⟩
      rw [h,show (ExponentialPairing.code v o) = Pairing.exponential.join v o by rfl,Pairing.split_join]
    · intro h
      refine ⟨(Pairing.exponential.split (a.eval w d)).1,?_⟩
      rw [h]
      exact (Pairing.join_split .exponential _).symm
  | entry a b ia ib => simp [graph,eval,ia,ib]
  | append a b ia ib => simp [graph,eval,ia,ib]
  | snoc a b ia ib => simp [graph,eval,ia,ib,concat_defined.iff]
  | ifEqual a b yes no ia ib iy ino =>
    by_cases h : a.eval w d = b.eval w d <;> simp [graph,eval,ia,ib,iy,ino,h]

def tag : Expression := .first (.previous .input)
def nodePayload : Expression := .second (.second (.previous .input))
def nodeLabel : Expression := .first (.second (.previous .input))

def coordinates : (n : ℕ) → Fin n → Expression
  | 0,k => k.elim0
  | n+1,k => TupleCoding.unpack Expression.first Expression.second .right n nodePayload k

def joinExpressions : (n : ℕ) → (Fin n → Expression) → Expression
  | 0,_ => .number 0
  | n+1,x => .append (x 0) (joinExpressions n (Fin.tail x))

def checkChildren (yes : Expression) : (n : ℕ) → (Fin n → Expression) → Expression
  | 0,_ => yes
  | n+1,x => .ifEqual (x 0) (.number 0) (.number 0) (checkChildren yes n (Fin.tail x))

def childExpression (n : ℕ) (k : Fin n) : Expression := .entry .history (coordinates n k)
def outputExpression (n : ℕ) : Expression := .snoc (joinExpressions n (childExpression n)) .input

def branch : ℕ → Expression
  | 0 => .ifEqual nodePayload (.number 0) (outputExpression 0) (.number 0)
  | n+1 => checkChildren (outputExpression (n+1)) (n+1) (childExpression (n+1))

def among (B : ℕ → Expression) : ℕ → Expression
  | 0 => .ifEqual tag (.number 0) (B 0) (.number 0)
  | n+1 => .ifEqual tag (.number (n+1)) (B (n+1)) (among B n)

def step (N : ℕ) : Expression := .ifEqual .input (.number 0) (.number 0) (among branch N)

def blueprint (N : ℕ) : PR.Blueprint 0 where
  zero := .mkSigma “o. o = 0”
  succ := (Expression.snoc .history (step N)).graph

def construction (N : ℕ) : PR.Construction M (blueprint N) where
  zero _ := 0
  succ _ d w := concat w ((step N).eval w d)
  zero_defined := .mk fun v => by simp [blueprint]
  succ_defined := .mk fun v => by
    change (Expression.snoc .history (step N)).graph.val.Evalb v ↔ v 0 = (Expression.snoc .history (step N)).eval (v 1) (v 2)
    simpa only [← Matrix.fun_eq_vec_three v] using (Expression.graph_eval
      (Expression.snoc .history (step N)) (v 0) (v 1) (v 2))

def table (N : ℕ) (d : M) := (construction (M := M) N).result ![] d
def occurrenceVector (N : ℕ) (d : M) : M := (step N).eval (table N d) d

def occurrenceGraph (N : ℕ) : 𝚺₁.Semisentence 2 := let T := (blueprint N).resultDef; let S := (step N).graph
  .mkSigma “o d. ∃ w, !T.val w d ∧ !S.val o w d”

instance table_defined (N : ℕ) : 𝚺₁-Function₁ (table (M := M) N) via (blueprint N).resultDef :=
  (construction N).result_defined

instance table_sigma (N : ℕ) : 𝚺₁-Function₁ (table (M := M) N) := (table_defined N).to_definable

instance table_definable (Γ n) (N : ℕ) : Γ-[n+1]-Function₁ (table (M := M) N) :=
  (table_sigma N (M := M)).of_sigmaOne

@[simp] theorem occurrenceGraph_eval (N : ℕ) (o d : M) :
    (occurrenceGraph N).val.Evalb ![o,d] ↔ o = occurrenceVector N d := by
  have th (w : M) : (blueprint N).resultDef.val.Evalb ![w,d] ↔ w = table N d := (table_defined N).iff
  simp [occurrenceGraph,occurrenceVector,th,Expression.graph_eval]

instance occurrence_defined (N : ℕ) : 𝚺₁-Function₁ (occurrenceVector (M := M) N) via occurrenceGraph N :=
  .mk fun v => by
    change (occurrenceGraph N).val.Evalb v ↔ v 0 = occurrenceVector N (v 1)
    simpa only [← Matrix.fun_eq_vec_two v] using occurrenceGraph_eval N (v 0) (v 1)

instance occurrence_sigma (N : ℕ) : 𝚺₁-Function₁ (occurrenceVector (M := M) N) := (occurrence_defined N).to_definable

instance occurrence_definable (Γ n) (N : ℕ) : Γ-[n+1]-Function₁ (occurrenceVector (M := M) N) :=
  (occurrence_sigma N (M := M)).of_sigmaOne

@[simp] theorem table_zero (N : ℕ) : table N (0 : M) = 0 := by simp [table,construction]
@[simp] theorem table_succ (N : ℕ) (d : M) :
    table N (d+1) = concat (table N d) (occurrenceVector N d) := by simp [table,construction,occurrenceVector]

@[simp] theorem table_length (N : ℕ) (d : M) : len (table N d) = d := by
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ d ih => simp [ih]

theorem table_lookup (N : ℕ) (a d : M) (ha : a < d) :
    nth (table N d) a = occurrenceVector N a := by
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp at ha
  case succ d ih =>
    have h : a ≤ d := Arithmetic.lt_succ_iff_le.mp ha
    rcases Arithmetic.le_def.mp h with he | h
    · subst a
      rw [table_succ]
      exact concat_nth_len' (table N d) (occurrenceVector N d) (table_length N d)
    · rw [table_succ,concat_nth_lt _ _ (by simpa only [table_length] using h),ih h]

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
