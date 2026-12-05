/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxRecordGraphs

/-! # Translating the individual records of the two syntax encodings -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
namespace Constructor
variable {d : ℕ}
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open RecordExpression

def all (d : ℕ) : List (Constructor d) :=
  [.variableName,.equality,.negation,.implication,.quantifier] ++
  List.ofFn (Constructor.functionSymbol (d := d)) ++ List.ofFn (Constructor.relationSymbol (d := d))

theorem mem_all (c : Constructor d) : c ∈ all d := by
  cases c <;> simp [all,List.mem_ofFn] <;> tauto

def printed (c : Constructor d) (l : RecordExpression) : RecordExpression :=
  .cons (.number c.tag) (if c.labelled then .cons l (.number 0) else .number 0)

@[simp] theorem printed_eval (c : Constructor d) (l : RecordExpression) (x : M) :
    (printed c l).eval x = c.record (l.eval x) := by
  cases h : c.labelled <;> simp [printed,record,eval,h]

def arityExpression : (n : ℕ) → Fin (n+1) → RecordExpression → RecordExpression
  | 0,_,x => x
  | n+1,k,x => Fin.lastCases (.pair x (.number 1))
      (fun j => .pair (arityExpression n j x) (.number 0)) k

@[simp] theorem arityExpression_eval (n : ℕ) (k : Fin (n+1)) (l : RecordExpression) (x : M) :
    (arityExpression n k l).eval x = arityInput n k (l.eval x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [arityExpression,arityInput,eval,ih]

def left (x : RecordExpression) : RecordExpression := .pair x (.number 0)
def right (x : RecordExpression) : RecordExpression := .pair x (.number 1)

def native : Constructor d → RecordExpression → RecordExpression
  | .variableName,x => left (left x)
  | .functionSymbol k,x => left (right (arityExpression d k (left x)))
  | .equality,_ => right (left (left (left (left (left (.number 0))))))
  | .relationSymbol k,x => right (left (left (left (right (arityExpression d k (left x))))))
  | .negation,_ => right (left (left (right (.number 0))))
  | .implication,_ => right (left (right (left (.number 0))))
  | .quantifier,x => right (right (left x))

@[simp] theorem native_eval (c : Constructor d) (l : RecordExpression) (x : M) :
    (c.native l).eval x = c.polynomialRecord (l.eval x) := by
  cases c <;> simp [native,polynomialRecord,left,right,eval]

def peel : ℕ → RecordExpression → RecordExpression
  | 0,x => x
  | n+1,x => peel n (.first x)

def arityDepth : (n : ℕ) → Fin (n+1) → ℕ
  | 0,_ => 0
  | n+1,k => Fin.lastCases 1 (fun j => arityDepth n j + 1) k

theorem peel_arity (n : ℕ) (k : Fin (n+1)) (l : RecordExpression) (x y : M)
    (h : l.eval x = arityInput n k y) : (peel (arityDepth n k) l).eval x = y := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih =>
    revert h
    refine Fin.lastCases ?_ (fun j => ?_) k
    · intro h
      simpa [arityDepth,peel,eval,arityInput] using congrArg (fun m : M => π₁ m) h
    · intro h
      simp only [arityDepth,Fin.lastCases_castSucc,peel]
      apply ih
      simpa [eval,arityInput] using congrArg (fun m : M => π₁ m) h

/-- A coefficient is read at its own projection in the polynomial record. -/
def readNativeLabel : Constructor d → RecordExpression
  | .variableName => peel 2 .input
  | .functionSymbol k => .first (peel (arityDepth d k) (peel 2 .input))
  | .relationSymbol k => .first (peel (arityDepth d k) (peel 5 .input))
  | .quantifier => peel 3 .input
  | _ => .number 0

theorem readNativeLabel_eval (c : Constructor d) (l : M) (h : c.labelled = true) :
    c.readNativeLabel.eval (c.polynomialRecord l) = l := by
  cases c with
  | variableName => simp [readNativeLabel,polynomialRecord,peel,eval]
  | equality | negation | implication => simp [labelled] at h
  | quantifier => simp [readNativeLabel,polynomialRecord,peel,eval]
  | functionSymbol k =>
    simp only [readNativeLabel,eval]
    rw [peel_arity d k _ _ ⟪l,0⟫ (by simp [peel,eval,polynomialRecord])]
    simp
  | relationSymbol k =>
    simp only [readNativeLabel,eval]
    rw [peel_arity d k _ _ ⟪l,0⟫ (by simp [peel,eval,polynomialRecord])]
    simp

def toNative : List (Constructor d) → RecordExpression
  | [] => .number 0
  | c :: rest => let l := RecordExpression.label .input
    .ifEqual .input (c.printed l) (c.native l) (toNative rest)

def fromNative : List (Constructor d) → RecordExpression
  | [] => .number 0
  | c :: rest => let l := c.readNativeLabel
    .ifEqual .input (c.native l) (c.printed l) (fromNative rest)

theorem toNative_eval (cs : List (Constructor d)) (c : Constructor d) (l : M) (hc : c ∈ cs) :
    (toNative cs).eval (c.record l) = c.polynomialRecord l := by
  induction cs with
  | nil => simp at hc
  | cons e cs ih =>
    simp only [toNative,eval,printed_eval,native_eval]
    split_ifs with h
    · exact ((same_record_iff _ _ _ _).mp h).symm
    · apply ih
      rcases List.mem_cons.mp hc with rfl | hr
      · exact (h ((record_eq_iff _ _ _ _).mpr
          ⟨rfl,fun hl => (label_record _ _ hl).symm⟩)).elim
      · exact hr

theorem fromNative_eval (cs : List (Constructor d)) (c : Constructor d) (l : M) (hc : c ∈ cs) :
    (fromNative cs).eval (c.polynomialRecord l) = c.record l := by
  induction cs with
  | nil => simp at hc
  | cons e cs ih =>
    simp only [fromNative,eval,printed_eval,native_eval]
    split_ifs with h
    · exact ((same_record_iff _ _ _ _).mpr h).symm
    · apply ih
      rcases List.mem_cons.mp hc with rfl | hr
      · exact (h ((polynomialRecord_eq_iff _ _ _ _).mpr
           ⟨rfl,fun hl => (readNativeLabel_eval _ _ hl).symm⟩)).elim
      · exact hr

end Constructor
end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
