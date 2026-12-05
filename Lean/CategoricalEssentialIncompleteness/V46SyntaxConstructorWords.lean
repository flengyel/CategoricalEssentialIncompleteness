/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxRecordCarriers

/-! # Ordered argument words and the last constructor in Proposition 6.5 -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding Constructor

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Coordinates of the categorical power, with terminal value at arity zero. -/
def argumentTuple : (n : ℕ) → (Fin n → M) → M
  | 0,_ => 0
  | 1,w => w 0
  | n+2,w => ⟪argumentTuple (n+1) (fun k => w k.castSucc),w (Fin.last (n+1))⟫

def argumentWords : (n : ℕ) → (Fin n → M) → M
  | 0,_ => 0
  | 1,w => w 0
  | n+2,w => Words.append (argumentWords (n+1) (fun k => w k.castSucc)) (w (Fin.last (n+1)))

theorem power_shape (p : RawPolynomial) (hp : ∀ x : M, shape p x = 0)
    (n : ℕ) (w : Fin n → M) : shape (SyntaxPolynomial.power p n) (argumentTuple n w) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact hp _
    | succ n => simp [SyntaxPolynomial.power,argumentTuple,shape,ih,hp]

theorem power_words (p : RawPolynomial) (hp : ∀ x : M, childrenWord p x = x)
    (n : ℕ) (w : Fin n → M) :
    childrenWord (SyntaxPolynomial.power p n) (argumentTuple n w) = argumentWords n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact hp _
    | succ n => simp [SyntaxPolynomial.power,argumentTuple,argumentWords,childrenWord,ih,hp]

variable (σ : ℕ → Carrier)
theorem arity_shape (d : ℕ) (k : Fin (d+1)) (l : M) (w : Fin k.val → M) :
    shape (SyntaxPolynomial.constructors σ d) (arityInput d k ⟪l,argumentTuple k.val w⟫) =
      arityInput d k ⟪l,0⟫ := by
  induction d with
  | zero =>
    obtain rfl := Fin.eq_zero k
    simp [SyntaxPolynomial.constructors,arityInput,SyntaxPolynomial.power,argumentTuple,shape]
  | succ d ih =>
    revert w
    refine Fin.lastCases ?_ (fun j => ?_) k
    · intro w
      simp [SyntaxPolynomial.constructors,arityInput,shape,power_shape .term (M := M) (fun _ => rfl)]
    · intro w
      simp [SyntaxPolynomial.constructors,arityInput,shape,ih]

theorem arity_words (d : ℕ) (k : Fin (d+1)) (l : M) (w : Fin k.val → M) :
    childrenWord (SyntaxPolynomial.constructors σ d) (arityInput d k ⟪l,argumentTuple k.val w⟫) =
      argumentWords k.val w := by
  induction d with
  | zero =>
    obtain rfl := Fin.eq_zero k
    simp [SyntaxPolynomial.constructors,arityInput,SyntaxPolynomial.power,argumentTuple,argumentWords,childrenWord]
  | succ d ih =>
    revert w
    refine Fin.lastCases ?_ (fun j => ?_) k
    · intro w
      simp [SyntaxPolynomial.constructors,arityInput,childrenWord,power_words .term (M := M) (fun _ => rfl)]
    · intro w
      simp [SyntaxPolynomial.constructors,arityInput,childrenWord,ih]

variable {d : ℕ}

/-- The input of the indicated constructor in the original polynomial. -/
def rootInput : (c : Constructor d) → M → (Fin c.arity → M) → M
  | .variableName,x,_ => ⟪x,0⟫
  | .functionSymbol k,f,w => ⟪arityInput d k ⟪f,argumentTuple k.val w⟫,1⟫
  | .equality,_,w => ⟪⟪⟪⟪argumentTuple 2 w,0⟫,0⟫,0⟫,0⟫
  | .relationSymbol k,r,w => ⟪⟪⟪⟪arityInput d k ⟪r,argumentTuple k.val w⟫,1⟫,0⟫,0⟫,0⟫
  | .negation,_,w => ⟪⟪⟪w (0 : Fin 1),1⟫,0⟫,0⟫
  | .implication,_,w => ⟪⟪argumentTuple 2 w,1⟫,0⟫
  | .quantifier,x,w => ⟪⟪x,w (0 : Fin 1)⟫,1⟫

theorem constructor_word (V : Carrier) (π : ℕ → Carrier)
    (c : Constructor d) (l : M) (w : Fin c.arity → M) :
    constructor c.hasFormulaSort (if c.hasFormulaSort then formulaShape V π d else termShape V σ d)
        (rootInput c l w) = concat (argumentWords c.arity w) (c.polynomialRecord l) := by
  cases c <;> simp [hasFormulaSort,termShape,formulaShape,SyntaxPolynomial.termExpression,
    SyntaxPolynomial.formulaExpression,constructor,shape,childrenWord,rootInput,polynomialRecord,
    arity_shape,arity_words,arity,SyntaxPolynomial.power,argumentTuple,argumentWords]

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
