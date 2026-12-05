/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ExponentialListsPrimrec
public import CategoricalEssentialIncompleteness.V46NamedPostfixEncoding

/-! # The constructor records of Proposition 6.5

Each variable, function, relation and quantifier record carries its original
label. Equality, negation and implication have one-entry records. The tag
assignment distinguishes both the constructor and the arity.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords

inductive Constructor (d : ℕ) where
  | variableName
  | equality
  | negation
  | implication
  | quantifier
  | functionSymbol (k : Fin (d + 1))
  | relationSymbol (k : Fin (d + 1))
  deriving DecidableEq

namespace Constructor
variable {d : ℕ}

def tag : Constructor d → ℕ
  | .variableName => 0
  | .equality => 1
  | .negation => 2
  | .implication => 3
  | .quantifier => 4
  | .functionSymbol k => 5 + 2 * k.val
  | .relationSymbol k => 6 + 2 * k.val

theorem tag_injective : Function.Injective (tag (d := d)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [tag] <;> omega

def labelled : Constructor d → Bool
  | .variableName | .quantifier | .functionSymbol _ | .relationSymbol _ => true
  | .equality | .negation | .implication => false

def hasFormulaSort : Constructor d → Bool
  | .variableName | .functionSymbol _ => false
  | _ => true

def arity : Constructor d → ℕ
  | .variableName => 0
  | .functionSymbol k | .relationSymbol k => k.val
  | .equality | .implication => 2
  | .negation | .quantifier => 1

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def record (c : Constructor d) (label : M) : M :=
  ExponentialLists.cons (c.tag : M) (if c.labelled then ExponentialLists.cons label 0 else 0)

@[simp] theorem length_record (c : Constructor d) (l : M) :
    ExponentialLists.length (c.record l) = if c.labelled then 2 else 1 := by
  cases c <;> simp [record,labelled,one_add_one_eq_two]

@[simp] theorem tag_record (c : Constructor d) (l : M) :
    ExponentialLists.entry (c.record l) 0 = (c.tag : M) := by simp [record]

theorem label_record (c : Constructor d) (l : M) (h : c.labelled = true) :
    ExponentialLists.entry (c.record l) 1 = l := by
  have hs := ExponentialLists.entry_cons_succ (c.tag : M) (ExponentialLists.cons l 0) 0
  simpa [record,h] using hs

theorem record_eq_iff (c e : Constructor d) (l m : M) :
    c.record l = e.record m ↔ c = e ∧ (c.labelled = true → l = m) := by
  constructor
  · intro h
    have ht : (c.tag : M) = (e.tag : M) := by
      simpa only [tag_record] using congrArg (fun r => ExponentialLists.entry r 0) h
    have he : c = e := tag_injective (Nat.cast_injective ht)
    subst e
    refine ⟨rfl,fun hl => ?_⟩
    simpa only [label_record c _ hl] using congrArg (fun r => ExponentialLists.entry r 1) h
  · rintro ⟨rfl,h⟩
    cases hc : c.labelled
    · simp [record,hc]
    · rw [h hc]

theorem record_ne_zero (c : Constructor d) (l : M) : c.record l ≠ 0 :=
  ne_of_gt (ExponentialLists.cons_pos _ _)

theorem record_primrec (c : Constructor d) : Primrec (c.record (M := ℕ)) := by
  have pr : Primrec₂ (ExponentialLists.cons (M := ℕ)) :=
    Primrec.succ.comp₂ ExponentialPairing.code_primrec
  cases hc : c.labelled
  · apply (Primrec.const (ExponentialLists.cons c.tag 0)).of_eq
    intro n
    simp [record,hc]
  · apply (pr.comp (Primrec.const c.tag) (pr.comp Primrec.id (Primrec.const 0))).of_eq
    intro n
    simp [record,hc]

end Constructor
end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
