/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ExponentialProjections
public import CategoricalEssentialIncompleteness.V46SyntacticDerivationTuples

/-! # Ordered premise codes in Lemma 6.8

The categorical power and the numerical test can use different pairings and different
parenthesizations. A change of code decodes the source coordinates and pairs them in
their original order. Its graph is arithmetic in every model of PA. -/

@[expose] public section

noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.TupleCoding

inductive Pairing where
  | square
  | exponential

inductive Association where
  | left
  | right

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def Pairing.graph : Pairing → 𝚺₁.Semisentence 3
  | .square => .mkSigma “z a b. !pairDef.val z a b”
  | .exponential => ExponentialPairing.graph

def Pairing.join : Pairing → M → M → M
  | .square => Arithmetic.pair
  | .exponential => ExponentialPairing.code

@[simp] theorem Pairing.graph_eval (k : Pairing) (z a b : M) :
    k.graph.val.Evalb ![z,a,b] ↔ z = k.join a b := by
  cases k <;> simp [Pairing.graph, Pairing.join]

def Pairing.split : Pairing → M → M × M
  | .square, z => Arithmetic.unpair z
  | .exponential, z => Classical.choose (ExponentialPairing.graph_inverse_existsUnique z).exists

@[simp] theorem Pairing.join_split (k : Pairing) (z : M) :
    k.join (k.split z).1 (k.split z).2 = z := by
  cases k with
  | square => exact Arithmetic.pair_unpair z
  | exponential =>
    exact ((ExponentialPairing.graph_eval _ _ _).mp
      (Classical.choose_spec (ExponentialPairing.graph_inverse_existsUnique z).exists)).symm

@[simp] theorem Pairing.split_join (k : Pairing) (a b : M) :
    k.split (k.join a b) = (a,b) := by
  cases k with
  | square => exact Arithmetic.unpair_pair a b
  | exponential =>
    have h := ExponentialPairing.code_injective
      (Pairing.join_split .exponential (ExponentialPairing.code a b))
    exact Prod.ext h.1 h.2

/-- Pairing and projection expressions with one numerical input. -/
inductive Expression where
  | input
  | first (k : Pairing) (e : Expression)
  | second (k : Pairing) (e : Expression)
  | pair (k : Pairing) (a b : Expression)

def Expression.value : Expression → M → M
  | .input, x => x
  | .first k e, x => (k.split (e.value x)).1
  | .second k e, x => (k.split (e.value x)).2
  | .pair k a b, x => k.join (a.value x) (b.value x)

def Expression.graph : Expression → 𝚺₁.Semisentence 2
  | .input => .mkSigma “x y. x = y”
  | .first k e => let E := e.graph; let K := k.graph
    .mkSigma “x y. ∃ z b, !E.val x z ∧ !K.val z y b”
  | .second k e => let E := e.graph; let K := k.graph
    .mkSigma “x y. ∃ z a, !E.val x z ∧ !K.val z a y”
  | .pair k a b => let A := a.graph; let B := b.graph; let K := k.graph
    .mkSigma “x y. ∃ u v, !A.val x u ∧ !B.val x v ∧ !K.val y u v”

@[simp] theorem Expression.graph_eval (e : Expression) (x y : M) :
    e.graph.val.Evalb ![x,y] ↔ y = e.value x := by
  induction e generalizing y with
  | input => simp [graph, value, eq_comm]
  | first k e ih =>
    simp [graph, value, ih]
    constructor
    · rintro ⟨b, h⟩
      simp [h]
    · intro h
      exact ⟨(k.split (e.value x)).2, by rw [h, Pairing.join_split]⟩
  | second k e ih =>
    simp [graph, value, ih]
    constructor
    · rintro ⟨a, h⟩
      simp [h]
    · intro h
      exact ⟨(k.split (e.value x)).1, by rw [h, Pairing.join_split]⟩
  | pair k a b ia ib => simp [graph, value, ia, ib]

private theorem square_nat (a b : ℕ) : Arithmetic.pair a b = Nat.pair a b := by
  simp only [Arithmetic.pair, Nat.pair]
  split_ifs <;> rfl

private theorem split_nat (k : Pairing) (z : ℕ) :
    k.split z = match k with
      | .square => Nat.unpair z
      | .exponential => (ExponentialPairing.first z, ExponentialPairing.second z) := by
  cases k with
  | square =>
    have h := Nat.pair_unpair z
    rw [← square_nat] at h
    change Arithmetic.unpair z = Nat.unpair z
    nth_rw 1 [← h]
    exact Arithmetic.unpair_pair _ _
  | exponential =>
    have h := ExponentialPairing.code_first_second z
    nth_rw 1 [← h]
    exact Pairing.split_join .exponential _ _

theorem Expression.primrec (e : Expression) : Primrec (e.value (M := ℕ)) := by
  induction e with
  | input => exact Primrec.id
  | first k e ih =>
    cases k with
    | square =>
      exact (Primrec.fst.comp (Primrec.unpair.comp ih)).of_eq
        (fun x => by simp [value, split_nat])
    | exponential =>
      exact (ExponentialPairing.first_primrec.comp ih).of_eq
        (fun x => by simp [value, split_nat])
  | second k e ih =>
    cases k with
    | square =>
      exact (Primrec.snd.comp (Primrec.unpair.comp ih)).of_eq
        (fun x => by simp [value, split_nat])
    | exponential =>
      exact (ExponentialPairing.second_primrec.comp ih).of_eq
        (fun x => by simp [value, split_nat])
  | pair k a b ia ib =>
    cases k with
    | square => exact (Primrec₂.natPair.comp ia ib).of_eq (fun x => (square_nat _ _).symm)
    | exponential => exact ExponentialPairing.code_primrec.comp ia ib

/-- A positive tuple has one more entry than the recursion index. -/
def pack {α : Type} (q : α → α → α) : Association → (n : ℕ) → (Fin (n + 1) → α) → α
  | _, 0, a => a 0
  | .left, n + 1, a => q (pack q .left n (Fin.init a)) (a (Fin.last _))
  | .right, n + 1, a => q (a 0) (pack q .right n (Fin.tail a))

def unpack {α : Type} (f s : α → α) : Association → (n : ℕ) → α → Fin (n + 1) → α
  | _, 0, x => fun _ => x
  | .left, n + 1, x => Fin.snoc (unpack f s .left n (f x)) (s x)
  | .right, n + 1, x => Fin.cons (f x) (unpack f s .right n (s x))

def coordinates (k : Pairing) :=
  unpack (fun x : M => (k.split x).1) (fun x : M => (k.split x).2)

theorem coordinates_pack (k : Pairing) (o : Association) (n : ℕ) (a : Fin (n+1) → M) :
    coordinates k o n (pack k.join o n a) = a := by
  induction n with
  | zero => funext i; exact congrArg a (Fin.eq_zero i).symm
  | succ n ih =>
    cases o with
    | left =>
      simp only [coordinates, unpack, pack, Pairing.split_join]
      change Fin.snoc (coordinates k .left n (pack k.join .left n (Fin.init a)))
        (a (Fin.last _)) = a
      rw [ih, Fin.snoc_init_self]
    | right =>
      simp only [coordinates, unpack, pack, Pairing.split_join]
      change Fin.cons (a 0)
        (coordinates k .right n (pack k.join .right n (Fin.tail a))) = a
      rw [ih, Fin.cons_self_tail]

theorem pack_coordinates (k : Pairing) (o : Association) (n : ℕ) (x : M) :
    pack k.join o n (coordinates k o n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases o with
    | left =>
      simp only [pack, coordinates, unpack, Fin.init_snoc, Fin.snoc_last]
      exact (congrArg (fun u => k.join u (k.split x).2) (ih (k.split x).1)).trans
        (k.join_split x)
    | right =>
      simp only [pack, coordinates, unpack, Fin.tail_cons, Fin.cons_zero]
      exact (congrArg (k.join (k.split x).1) (ih (k.split x).2)).trans (k.join_split x)

private theorem value_pack (k : Pairing) (o : Association) (n : ℕ)
    (a : Fin (n+1) → Expression) (x : M) :
    (pack (.pair k) o n a).value x = pack k.join o n (fun i => (a i).value x) := by
  induction n with
  | zero => rfl
  | succ n ih => cases o <;> simp only [pack, Expression.value, ih] <;> rfl

private theorem value_unpack (k : Pairing) (o : Association) (n : ℕ) (e : Expression)
    (i : Fin (n+1)) (x : M) :
    (unpack (.first k) (.second k) o n e i).value x =
      coordinates k o n (e.value x) i := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    cases o with
    | left =>
      induction i using Fin.lastCases <;>
        simp [coordinates, unpack, Expression.value, ih]
    | right =>
      induction i using Fin.cases <;>
        simp [coordinates, unpack, Expression.value, ih]

/-- The arity-zero conversion fixes zero. At positive arity the source and target
pairings may differ independently of their parenthesizations. -/
def conversion (k : Pairing) (o : Association) (l : Pairing) (p : Association) :
    ℕ → Expression
  | 0 => .input
  | n + 1 => pack (.pair l) p n (unpack (.first k) (.second k) o n .input)

theorem conversion_pack (k l : Pairing) (o p : Association) (n : ℕ)
    (a : Fin (n+1) → M) :
    (conversion k o l p (n+1)).value (pack k.join o n a) = pack l.join p n a := by
  simp only [conversion, value_pack, value_unpack, Expression.value, coordinates_pack]

@[simp] theorem conversion_inverse (k l : Pairing) (o p : Association) (n : ℕ) (x : M) :
    (conversion l p k o n).value ((conversion k o l p n).value x) = x := by
  cases n with
  | zero => rfl
  | succ n =>
    let a := coordinates k o n x
    have hx : pack k.join o n a = x := pack_coordinates k o n x
    calc
      _ = (conversion l p k o (n+1)).value
          ((conversion k o l p (n+1)).value (pack k.join o n a)) := by rw [hx]
      _ = pack k.join o n a := by rw [conversion_pack, conversion_pack]
      _ = x := hx

def inverseSentence (e d : Expression) : ArithmeticSentence :=
  let E := e.graph
  let D := d.graph
  “∀ x, ∃ y, !E.val x y ∧ ∀ z, (!D.val y z ↔ z = x)”

/-- PA proves both inverse equations by interchanging the pairings and associations. -/
theorem conversion_inverse_PA (k l : Pairing) (o p : Association) (n : ℕ) :
    𝗣𝗔 ⊢ inverseSentence (conversion k o l p n) (conversion l p k o n) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  simp [inverseSentence]

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.TupleCoding
