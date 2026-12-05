/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxPolynomialRecords
public import CategoricalEssentialIncompleteness.V46SyntacticSyntaxPrimitiveVectors

/-! # Arithmetic graphs of the translations on syntax records -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords

/-- Expressions on one record. Pairing is the native polynomial pairing;
prepending and reading the second entry use the manuscript's list convention. -/
inductive RecordExpression where
  | input
  | number (n : ℕ)
  | pair (left right : RecordExpression)
  | first (value : RecordExpression)
  | cons (head tail : RecordExpression)
  | label (value : RecordExpression)
  | ifEqual (left right yes no : RecordExpression)

namespace RecordExpression
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def graph : RecordExpression → 𝚺₁.Semisentence 2
  | .input => .mkSigma “o x. o = x”
  | .number n => .mkSigma “o x. o = !!(FiniteSigmaOne.numeralTerm n)”
  | .pair a b => let A := a.graph; let B := b.graph
    .mkSigma “o x. ∃ l r, !A.val l x ∧ !B.val r x ∧ !pairDef.val o l r”
  | .first a => let A := a.graph
    .mkSigma “o x. ∃ l r, !A.val l x ∧ !pairDef.val l o r”
  | .cons a b => let A := a.graph; let B := b.graph; let P := ExponentialPairing.graph
    .mkSigma “o x. ∃ l r z, !A.val l x ∧ !B.val r x ∧ !P.val z l r ∧ o = z + 1”
  | .label a => let A := a.graph; let E := ExponentialLists.entryGraph
    .mkSigma “o x. ∃ u, !A.val u x ∧ !E.val o u 1”
  | .ifEqual a b y n => let A := a.graph; let B := b.graph; let Y := y.graph; let N := n.graph
    .mkSigma “o x. ∃ l r, !A.val l x ∧ !B.val r x ∧
      ((l = r ∧ !Y.val o x) ∨ (l ≠ r ∧ !N.val o x))”

def eval : RecordExpression → M → M
  | .input,x => x
  | .number n,_ => (n : M)
  | .pair a b,x => ⟪a.eval x, b.eval x⟫
  | .first a,x => π₁ (a.eval x)
  | .cons a b,x => ExponentialLists.cons (a.eval x) (b.eval x)
  | .label a,x => ExponentialLists.entry (a.eval x) 1
  | .ifEqual a b y n,x => if a.eval x = b.eval x then y.eval x else n.eval x

@[simp] theorem graph_eval (a : RecordExpression) (o x : M) :
    a.graph.val.Evalb ![o,x] ↔ o = a.eval x := by
  induction a generalizing o with
  | input => simp [graph,eval]
  | number n => simp [graph,eval,FiniteSigmaOne.numeralTerm,numeral_eq_natCast_app]
  | pair a b ih ik => simp [graph,eval,ih,ik]
  | first a ih =>
    simp [graph,eval,ih]
    constructor
    · rintro ⟨r,h⟩
      rw [h]
      simp
    · rintro rfl
      exact ⟨π₂ (a.eval x),(pair_unpair _).symm⟩
  | cons a b ih ik => simp [graph,eval,ih,ik,ExponentialLists.cons]
  | label a ih => simp [graph,eval,ih]
  | ifEqual a b y n ia ib iy ine =>
    by_cases h : a.eval x = b.eval x <;> simp [graph,eval,ia,ib,iy,ine,h]

instance eval_defined (a : RecordExpression) : 𝚺₁-Function₁ (a.eval : M → M) via a.graph :=
  .mk fun v => by
    change a.graph.val.Evalb v ↔ v 0 = a.eval (v (Fin.succ 0))
    rw [Fin.succ_zero_eq_one]
    simpa only [← Matrix.fun_eq_vec_two v] using a.graph_eval (v 0) (v 1)

instance eval_definable (a : RecordExpression) : 𝚺₁-Function₁ (a.eval : M → M) :=
  (eval_defined a).to_definable

theorem eval_primrec (a : RecordExpression) : Primrec (a.eval (M := ℕ)) := by
  induction a with
  | input => exact Primrec.id
  | number n => exact Primrec.const _
  | pair a b ia ib =>
    apply (Primrec₂.natPair.comp ia ib).of_eq
    intro x
    simp [eval,nat_pair_eq]
  | first a ih =>
    apply ((Primrec.fst.comp Primrec.unpair).comp ih).of_eq
    intro x
    have h : Arithmetic.pair (Nat.unpair (a.eval x)).1 (Nat.unpair (a.eval x)).2 = a.eval x := by
      rw [nat_pair_eq,Nat.pair_unpair]
    simpa [eval] using congrArg (fun v : ℕ => π₁ v) h
  | cons a b ia ib => exact (Primrec.succ.comp₂ ExponentialPairing.code_primrec).comp ia ib
  | label a ih =>
    exact SyntacticSyntax.NatVectors.nth_primrec.comp (ExponentialLists.decode_primrec.comp ih)
      (Primrec.const 1)
  | ifEqual a b y n ia ib iy ine =>
    apply (Primrec.ite (Primrec.eq.comp ia ib) iy ine).of_eq
    intro x
    by_cases h : a.eval x = b.eval x <;> simp [eval,h]
end RecordExpression
end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
