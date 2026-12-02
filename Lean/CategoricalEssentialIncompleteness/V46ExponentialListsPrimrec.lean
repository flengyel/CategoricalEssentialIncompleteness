/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ExponentialLists
public import Mathlib.Computability.Primrec.List

/-! # Primitive-recursive translations between the two sequence codes -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.ExponentialLists

private theorem recode_primrec (f head tail : ℕ → ℕ) (out : ℕ → ℕ → ℕ)
    (hh : Primrec head) (ht : Primrec tail) (ho : Primrec₂ out)
    (decrease : ∀ w, tail w ≤ w) (nil : f 0 = 0)
    (step : ∀ w, f (w+1) = out (head w) (f (tail w)) + 1) : Primrec f := by
  let children (w : ℕ) := if w = 0 then [] else [tail w.pred]
  let combine (w : ℕ) (l : List ℕ) := if w = 0 then 0 else out (head w.pred) l.headI + 1
  have hc : Primrec children := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const []) (Primrec.list_cons.comp (ht.comp Primrec.pred) (Primrec.const []))
  have hb : Primrec₂ combine := Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.const 0) (Primrec.succ.comp (ho.comp (hh.comp (Primrec.pred.comp Primrec.fst))
      (Primrec.list_headI.comp Primrec.snd)))
  apply Primrec.nat_omega_rec' f (m := id) Primrec.id hc (Primrec.option_some.comp₂ hb)
  · intro w v hv
    cases w with
    | zero => simp [children] at hv
    | succ w =>
      have he : v = tail w := by simpa [children] using hv
      exact he ▸ Nat.lt_succ_of_le (decrease w)
  · intro w
    cases w with
    | zero => simp [children,combine,nil]
    | succ w => simp [children,combine,step]

private theorem square_nat (a b : ℕ) : Arithmetic.pair a b = Nat.pair a b := by
  simp only [Arithmetic.pair,Nat.pair]
  split_ifs <;> rfl

theorem encode_primrec : Primrec (encode (M := ℕ)) := by
  refine recode_primrec encode (fun w => (Nat.unpair w).1) (fun w => (Nat.unpair w).2)
    ExponentialPairing.code (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
    ExponentialPairing.code_primrec ?_ encode_nil ?_
  · exact Nat.unpair_right_le
  · intro w
    have h : Arithmetic.pair (Nat.unpair w).1 (Nat.unpair w).2 = w := by
      rw [square_nat,Nat.pair_unpair]
    calc
      encode (w+1) = encode (adjoin (Nat.unpair w).1 (Nat.unpair w).2) := congrArg encode
        (by rw [FiniteSigmaOne.canonical_adjoin,h])
      _ = _ := encode_adjoin _ _

theorem decode_primrec : Primrec (decode (M := ℕ)) := by
  refine recode_primrec decode ExponentialPairing.first ExponentialPairing.second
    Nat.pair ExponentialPairing.first_primrec ExponentialPairing.second_primrec
    Primrec₂.natPair ?_ decode_nil ?_
  · intro w
    have h := (ExponentialPairing.code_bounds (ExponentialPairing.first w)
      (ExponentialPairing.second w)).2
    rw [ExponentialPairing.code_first_second] at h
    rcases Arithmetic.le_def.mp h with he | ht
    · exact Nat.le_of_eq he
    · exact Nat.le_of_lt ht
  · intro w
    have h : cons (ExponentialPairing.first w) (ExponentialPairing.second w) = w+1 := by
      rw [cons,ExponentialPairing.code_first_second]
    nth_rw 1 [← h]
    rw [decode_cons,FiniteSigmaOne.canonical_adjoin,square_nat]

end CategoricalEssentialIncompleteness.V46.ExponentialLists
