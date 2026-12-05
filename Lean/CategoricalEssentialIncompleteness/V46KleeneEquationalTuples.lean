/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSystemCodes
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Computability.Primrec.List

/-! # The prime-power coordinates in Kleene's numbering

Section 45 of *Introduction to Metamathematics* defines the ith component
of a positive number as its exponent at the ith prime, and all components
of zero as zero. Section 52 codes a tuple of positive entities by raising
successive primes to their codes. The coordinate equations below hold for
the literal tuple code of every arity.
-/

@[expose] public section
noncomputable section

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational

open KleeneSystemCodes

def component (i n : ℕ) : ℕ := n.factorization (Nat.nth Nat.Prime i)

theorem power_primrec : Primrec₂ fun a n : ℕ => a^n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem divides_primrec : PrimrecRel (fun a n : ℕ => a ∣ n) :=
  (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).of_eq
    (fun _ => (Nat.dvd_iff_mod_eq_zero).symm)

theorem prime_primrec : PrimrecPred Nat.Prime := by
  have hr : PrimrecRel (fun d n : ℕ => d ∣ n → d = 1) :=
    (PrimrecPred.or divides_primrec.not (Primrec.eq.comp Primrec.fst (Primrec.const 1))).of_eq
      fun _ => or_iff_not_imp_left.trans (by simp)
  exact ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (hr.forall_lt.comp Primrec.id Primrec.id)).of_eq fun n => Nat.prime_def_lt.symm

theorem primeCount_primrec : Primrec (Nat.count Nat.Prime) := by
  let step (n z : ℕ) := z + if n.Prime then 1 else 0
  have hp : Primrec₂ step := Primrec.nat_add.comp Primrec.snd
    (Primrec.ite (prime_primrec.comp Primrec.fst) (Primrec.const 1) (Primrec.const 0))
  refine (Primrec.nat_rec₁ 0 hp).of_eq ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [step, Nat.count_succ, ih]

theorem factorial_primrec : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ (f := fun n (z : ℕ) => (n+1)*z) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq
    fun n => by induction n with
      | zero => rfl
      | succ n ih => simp [ih, Nat.factorial_succ]

private def primeBound : ℕ → ℕ := Nat.rec 2 fun _ b => b.factorial + 1

private theorem nthPrime_le_bound (n : ℕ) : Nat.nth Nat.Prime n ≤ primeBound n := by
  induction n with
  | zero => simp [primeBound]
  | succ n ih =>
    let b := primeBound n
    let p := Nat.minFac (b.factorial+1)
    have one : b.factorial + 1 ≠ 1 := by have := Nat.factorial_pos b; omega
    have hp : p.Prime := Nat.minFac_prime one
    have hbp : b < p := by
      apply lt_of_not_ge
      intro h
      have h₁ : p ∣ b.factorial := Nat.dvd_factorial hp.pos h
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right h₁).mpr (Nat.minFac_dvd _))
    have hn : Nat.nth Nat.Prime (n+1) ≤ p :=
      le_of_not_gt fun hi => (not_lt_of_ge (Nat.le_nth_of_lt_nth_succ hi hp)) (lt_of_le_of_lt ih hbp)
    exact hn.trans (Nat.minFac_le (Nat.succ_pos _))

theorem nthPrime_primrec : Primrec (Nat.nth Nat.Prime) := by
  have hb : Primrec primeBound :=
    Primrec.nat_rec₁ 2 ((Primrec.succ.comp factorial_primrec).comp Primrec.snd)
  apply Primrec.of_graph ⟨primeBound, hb, nthPrime_le_bound⟩
  have h := (prime_primrec.comp Primrec.snd).and
    (Primrec.eq.comp (primeCount_primrec.comp Primrec.snd) Primrec.fst)
  exact h.of_eq fun p => by
    change (p.2.Prime ∧ Nat.count Nat.Prime p.2 = p.1) ↔ Nat.nth Nat.Prime p.1 = p.2
    constructor
    · rintro ⟨hp, he⟩
      rw [← he, Nat.nth_count hp]
    · intro he
      rw [← he]
      exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _⟩

theorem component_primrec : Primrec₂ component := by
  have test : PrimrecRel (fun p : ℕ × ℕ => fun k : ℕ => (Nat.nth Nat.Prime p.1)^k ∣ p.2) :=
    divides_primrec.comp (power_primrec.comp (nthPrime_primrec.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.snd.comp Primrec.fst)
  refine (Primrec.nat_findGreatest Primrec.snd test).to₂.of_eq ?_
  intro i n
  by_cases hn : n = 0
  · simp [hn, component]
  · have pp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨?_, fun _ => (pp.pow_dvd_iff_le_factorization hn).mpr le_rfl, ?_⟩
    · exact (Nat.factorization_le_padicValNat (n := n) (p := Nat.nth Nat.Prime i)).trans
        (Nat.padicValNat_le_self _)
    · intro a h _ hd
      exact (not_le_of_gt h) ((pp.pow_dvd_iff_le_factorization hn).mp hd)

theorem component_primePower (i j a : ℕ) :
    component i ((Nat.nth Nat.Prime j)^a) = if j = i then a else 0 := by
  let p := Nat.nth Nat.Prime j
  have pp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  unfold component
  rw [pp.factorization_pow]
  simp [Finsupp.single_apply, p, (Nat.nth_injective Nat.infinite_setOfPred_prime).eq_iff]

theorem component_mul (i : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    component i (a*b) = component i a + component i b := by
  simp [component, Nat.factorization_mul ha hb]

theorem component_before_tuple (j i : ℕ) (xs : List ℕ) (hj : j < i) :
    component j (primeTupleFrom i xs) = 0 := by
  induction xs generalizing i with
  | nil => simp [primeTupleFrom, component]
  | cons a as ih =>
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    rw [primeTupleFrom, component_mul _ (pow_ne_zero _ hp.ne_zero) (primeTupleFrom_positive _ _).ne',
      component_primePower, ite_eq_right (Nat.ne_of_gt hj), ih (i+1) (by omega), zero_add]

theorem component_tuple (j i : ℕ) (xs : List ℕ) :
    component (i+j) (primeTupleFrom i xs) = xs[j]?.getD 0 := by
  induction xs generalizing i j with
  | nil => simp [component, primeTupleFrom]
  | cons a as ih =>
    have pp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    rw [primeTupleFrom, component_mul _ (pow_ne_zero _ pp.ne_zero) (primeTupleFrom_positive _ _).ne',
      component_primePower]
    cases j with
    | zero => simp [component_before_tuple i (i+1) as (by omega)]
    | succ j =>
      have he : i + (j+1) = (i+1)+j := by omega
      have hne : i ≠ i+(j+1) := by omega
      rw [ite_eq_right hne, zero_add, he, ih]
      simp

@[simp] theorem component_literal (j : ℕ) (xs : List ℕ) :
    component j (primeTupleFrom 0 xs) = xs[j]?.getD 0 := by
  simpa using component_tuple j 0 xs

end CategoricalEssentialIncompleteness.V46.KleeneEquational
