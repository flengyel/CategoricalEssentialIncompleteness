/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneInitialDeductions

/-! # Finite systems of equations for primitive-recursive functions

Mathlib's vector formulation of primitive recursion uses zero, successor,
projection, composition and primitive recursion. A definition tree supplies
the equations for its auxiliary functions. A path in the tree names its
function letter. The offset reserves the initial letters for other equations
in the same system. The final equation has the principal symbol at its head.
-/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
open List.Vector

/-- A definition by the five schemes of `Nat.Primrec'`, with the numerical function at its type. -/
inductive Definition : ∀ {n : ℕ}, (List.Vector ℕ n → ℕ) → Type
  | zero : @Definition 0 fun _ => 0
  | successor : @Definition 1 fun v => Nat.succ v.head
  | projection {n : ℕ} (i : Fin n) : Definition fun v => v.get i
  | composition {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ}
      (outer : Definition f) (inner : ∀ i, Definition (g i)) :
      Definition fun v => f (List.Vector.ofFn fun i => g i v)
  | recursion {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
      (base : Definition f) (step : Definition g) :
      Definition fun v : List.Vector ℕ (n+1) =>
        v.head.rec (f v.tail) fun j y => g (j ::ᵥ y ::ᵥ v.tail)

theorem exists_definition {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    Nonempty (Definition f) := by
  induction hf with
  | zero => exact ⟨.zero⟩
  | succ => exact ⟨.successor⟩
  | get i => exact ⟨.projection i⟩
  | comp _ _ _ ho hi => exact ⟨.composition (Classical.choice ho) (fun i => Classical.choice (hi i))⟩
  | prec _ _ hb hs => exact ⟨.recursion (Classical.choice hb) (Classical.choice hs)⟩

theorem exists_definition_of_primrec {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Primrec f) :
    Nonempty (Definition f) := exists_definition (Nat.Primrec'.of_prim hf)

def functionAt (offset : ℕ) (path : List ℕ) : ℕ := functionLetter (offset+Encodable.encode path)

theorem functionAt_injective (offset : ℕ) : Function.Injective (functionAt offset) := by
  intro a b h
  have h' := (indexedSymbol_increasing functionSymbol subscriptSymbol).injective h
  exact Encodable.encode_injective (Nat.add_left_cancel h')

def variableLetters (start n : ℕ) : List ℕ := List.ofFn (fun i : Fin n => variableLetter (start+i.val))

def application (offset : ℕ) (path : List ℕ) (args : List ℕ) : ℕ := applyFunction (functionAt offset path) args

def compositionRow (offset : ℕ) (path : List ℕ) (m n : ℕ) : ℕ :=
  let args := variableLetters 0 m
  let inner := List.ofFn (fun j : Fin n => application offset ((j.val+1)::path) args)
  equation (application offset path args) (application offset (0::path) inner)

def recursionRows (offset : ℕ) (path : List ℕ) (n : ℕ) : List ℕ :=
  let args := variableLetters 1 n
  let k := variableLetter 0
  let previous := application offset path (k::args)
  [equation (application offset path (zeroSymbol::args)) (application offset (0::path) args),
   equation (application offset path (fixedPair successorSymbol k::args))
     (application offset (1::path) (k::previous::args))]

/-- The auxiliary definitions precede the equations for the principal function. -/
def equations {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (offset : ℕ) :
    List ℕ → List ℕ := by
  induction d with
  | zero =>
    exact fun p => [equation (application offset p []) zeroSymbol]
  | successor =>
    exact fun p => [equation (application offset p [variableLetter 0]) (fixedPair successorSymbol (variableLetter 0))]
  | @projection n i =>
    exact fun p => [equation (application offset p (variableLetters 0 n)) (variableLetter i.val)]
  | @composition m n f g outer inner ho hi =>
    exact fun p => ho (0::p) ++ (List.ofFn (fun j : Fin n => hi j ((j.val+1)::p))).flatten ++
      [compositionRow offset p m n]
  | @recursion n f g base step hb hs =>
    exact fun p => hb (0::p) ++ hs (1::p) ++ recursionRows offset p n

def program {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (offset : ℕ) (path : List ℕ) : ℕ :=
  tuple (equations d offset path)

theorem equations_nonempty {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (offset : ℕ) (path : List ℕ) : equations d offset path≠[] := by
  cases d <;> simp [equations,recursionRows]

theorem program_pos {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (offset : ℕ) (path : List ℕ) :
    0<program d offset path := KleeneSystemCodes.primeTupleFrom_positive _ _

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
