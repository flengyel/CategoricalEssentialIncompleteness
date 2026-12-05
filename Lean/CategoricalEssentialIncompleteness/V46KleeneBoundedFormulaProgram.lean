/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedQuantifiers
public import CategoricalEssentialIncompleteness.V46KleeneWitnessGuard
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-! # A finite equational definition for a bounded formula

The definition tree depends only on the formula. In every PA model it computes
the truth value of that formula at arbitrary internal arguments. In the history
test the free variables of the bounded matrix occur in the order witness,
program, input and output.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.BoundedArithmetic

def TermProgram {n : ℕ} (t : ArithmeticSemiterm Empty n) : Prop :=
  ∃ d : Program n, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (v : Fin n → M), run d v=t.valb v

theorem term_program {n : ℕ} : (t : ArithmeticSemiterm Empty n) → TermProgram t
  | #i => ⟨projection i,fun _ _ _ _ => run_projection _ _⟩
  | &e => nomatch e
  | .func Language.Zero.zero _ => ⟨zero,fun _ _ _ _ => by simp⟩
  | .func Language.One.one _ => ⟨one,fun _ _ _ _ => by simp⟩
  | .func Language.Add.add u => by
    obtain ⟨a,ha⟩ := term_program (u 0)
    obtain ⟨b,hb⟩ := term_program (u 1)
    refine ⟨compose add ![a,b],?_⟩
    intro M _ _ v
    rw [run_binary,run_add,ha,hb]
    simp [Semiterm.val_func,Semiterm.valb]
  | .func Language.Mul.mul u => by
    obtain ⟨a,ha⟩ := term_program (u 0)
    obtain ⟨b,hb⟩ := term_program (u 1)
    refine ⟨compose mul ![a,b],?_⟩
    intro M _ _ v
    rw [run_binary,run_mul,ha,hb]
    simp [Semiterm.val_func,Semiterm.valb]

def FormulaProgram {n : ℕ} (B : ArithmeticSemisentence n) : Prop :=
  ∃ d : Program n, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (v : Fin n → M), run d v=bit (B.Evalb v)

private theorem eq_program {n : ℕ} (s t : ArithmeticSemiterm Empty n) :
    FormulaProgram (.rel Language.Eq.eq ![s,t]) := by
  obtain ⟨a,ha⟩ := term_program s
  obtain ⟨b,hb⟩ := term_program t
  refine ⟨compose isEqual ![a,b],?_⟩
  intro M _ _ v
  rw [run_binary,run_isEqual,ha,hb]
  simp

private theorem lt_program {n : ℕ} (s t : ArithmeticSemiterm Empty n) :
    FormulaProgram (.rel Language.LT.lt ![s,t]) := by
  obtain ⟨a,ha⟩ := term_program s
  obtain ⟨b,hb⟩ := term_program t
  refine ⟨compose isLess ![a,b],?_⟩
  intro M _ _ v
  rw [run_binary,run_isLess,ha,hb]
  simp

/-- Each bounded arithmetic formula admits a single definition by primitive
recursion which computes its truth value on all internal tuples. -/
theorem formula_program {n : ℕ} {B : ArithmeticSemisentence n} (hB : Hierarchy 𝚺 0 B) :
    FormulaProgram B := by
  classical
  apply sigma₁_induction' (P := fun _ φ => Hierarchy 𝚺 0 φ → FormulaProgram φ) (hB.mono (by simp))
  case hVerum => intro n _; exact ⟨one, fun _ _ _ _ => by simp⟩
  case hFalsum => intro n _; exact ⟨zero, fun _ _ _ _ => by simp⟩
  case hEQ => intro n s t _; exact eq_program s t
  case hNEQ =>
    intro n s t _
    obtain ⟨d,hd⟩ := eq_program s t
    exact ⟨negate d,fun M _ _ v => by simpa using run_negate (hd M v)⟩
  case hLT => intro n s t _; exact lt_program s t
  case hNLT =>
    intro n s t _
    obtain ⟨d,hd⟩ := lt_program s t
    exact ⟨negate d,fun M _ _ v => by simpa using run_negate (hd M v)⟩
  case hAnd =>
    intro n φ ψ _ _ ih jh h
    obtain ⟨a,ha⟩ := ih (Hierarchy.and_iff.mp h).1
    obtain ⟨b,hb⟩ := jh (Hierarchy.and_iff.mp h).2
    exact ⟨conjoin a b,fun M _ _ v => by simpa using run_conjoin (ha M v) (hb M v)⟩
  case hOr =>
    intro n φ ψ _ _ ih jh h
    obtain ⟨a,ha⟩ := ih (Hierarchy.or_iff.mp h).1
    obtain ⟨b,hb⟩ := jh (Hierarchy.or_iff.mp h).2
    exact ⟨disjoin a b,fun M _ _ v => by simpa using run_disjoin (ha M v) (hb M v)⟩
  case hBall =>
    intro n t φ _ ih h
    obtain ⟨a,ha⟩ := term_program t
    obtain ⟨b,hb⟩ := ih ((Hierarchy.ball_iff (t := Rew.bShift t) (by simp)).mp h)
    refine ⟨boundedAll a b,?_⟩
    intro M _ _ v
    simpa [ha M v] using all_spec a b v _ (fun j => hb M (j :> v))
  case hExs =>
    intro n ψ _ ih h
    cases h with
    | @bexs _ _ _ φ _ ht hφ =>
      obtain ⟨t,rfl⟩ := Rew.positive_iff.mp ht
      obtain ⟨a,ha⟩ := term_program t
      obtain ⟨b,hb⟩ := ih (by simp [hφ])
      refine ⟨boundedExists a b,?_⟩
      intro M _ _ v
      simpa [ha M v] using exists_spec a b v _ (fun j => hb M (j :> v))
  exact hB

def matrixProgram : Program 4 :=
  Classical.choose (formula_program BoundedHistoryCertificates.matrix.sigma_prop)

def checker : Program 4 := compose matrixProgram ![projection 3,projection 0,projection 1,projection 2]

theorem checker_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y w : M) :
    run checker ![e,x,y,w]=bit (BoundedHistoryCertificates.matrix.val.Evalb ![w,e,x,y]) := by
  rw [checker,run_compose]
  have e' : (fun i => run (![projection 3,projection 0,projection 1,projection 2] i) ![e,x,y,w])
      = ![w,e,x,y] := by
    funext i
    fin_cases i <;> apply run_projection
  rw [e']
  exact Classical.choose_spec (formula_program BoundedHistoryCertificates.matrix.sigma_prop) M _

theorem checker_nat (e x y w : ℕ) :
    checker.1 (List.Vector.ofFn ![e,x,y,w])=WitnessGuard.checkValue e x y w := by
  rw [← PrimitiveRecursiveEquations.value_nat checker.2, List.Vector.toList_ofFn]
  exact checker_eval e x y w

end CategoricalEssentialIncompleteness.V46.KleeneEquational.BoundedArithmetic
