/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrincipalConclusionPA

/-! # Kleene's ordered primes in PA

Section 45, function 18 of *Introduction to Metamathematics*, starts at
two and iterates the least prime exceeding its predecessor. Euclid's
factorial argument supplies the bound at every internal argument.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

def factorialBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y=1”
  succ := .mkSigma “y h i. y=(i+1)*h”

abbrev factorialGraph := factorialBlueprint.resultDef

def nextGraph : 𝚺₀.Semisentence 2 :=
  .mkSigma “p a. !isPrime.val p ∧ a<p ∧ ∀ r<p, a<r → ¬!isPrime.val r”

def primesBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y=2”
  succ := .mkSigma “y h i. !nextGraph.val y h”
abbrev primeGraph := primesBlueprint.resultDef

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺 1) inferInstance

def factorialConstruction : PR.Construction M factorialBlueprint where
  zero _ := 1
  succ _ i h := (i+1)*h
  zero_defined := .mk fun v => by simp [factorialBlueprint]
  succ_defined := .mk fun v => by simp [factorialBlueprint, Fin.isValue]

def factorial (n : M) : M := factorialConstruction.result ![] n

@[simp] theorem factorialGraph_eval (v n : M) : factorialGraph.val.Evalb ![v,n] ↔ v=factorial n := by
  have hz : (fun _ : Fin 0 => n) = ![] := Subsingleton.elim _ _
  simpa [factorial, hz] using (factorialConstruction (M := M)).result_defined_iff ![v,n]

@[simp] theorem factorial_zero : factorial (0:M)=1 := by simp [factorial,factorialConstruction]
@[simp] theorem factorial_succ (n : M) : factorial (n+1)=(n+1)*factorial n := by simp [factorial,factorialConstruction]

theorem factorial_pos (n : M) : 0<factorial n := by
  induction n using ISigma1.sigma1_succ_induction
  · let F : 𝚺₁.Semiformula M 2 := factorialGraph.rew Rew.emb
    exact ⟨.mkSigma “n. ∃ f, !F.val f n ∧ 0<f”,by intro v; simp [F]⟩
  case zero => simp
  case succ n ih => rw [factorial_succ]; exact mul_pos (by simp) ih

theorem dvd_factorial {d n : M} (hd : 0<d) (hn : d≤n) : d ∣ factorial n := by
  have Hall : ∀ i : M, d≤i → d∣factorial i := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · let F : 𝚺₁.Semiformula M 2 := factorialGraph.rew Rew.emb
      let D : 𝚺₀.Semiformula M 2 := dvd.rew Rew.emb
      exact ⟨.mkSigma “i. &d ≤ i → ∃ f, !F.val f i ∧ !D.val &d f”,by intro v; simp [F,D]⟩
    case zero => intro h; exact ((not_le_of_gt hd) h).elim
    case succ i ih =>
      intro hi
      rw [factorial_succ]
      rcases hi.lt_or_eq with h | rfl
      · exact dvd_mul_of_dvd_right (ih (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp h)) _
      · exact dvd_mul_right _ _
  exact Hall n hn

theorem prime_divisor (n : M) (hn : 1<n) : ∃ p : M, IsPrime p ∧ p∣n := by
  obtain ⟨p,⟨hp,hd⟩,hmin⟩ := InductionOnHierarchy.least_number 𝚺 1
    (P := fun a : M => 1<a ∧ a∣n) (by definability) (x := n) ⟨hn,dvd_refl n⟩
  refine ⟨p,⟨hp,?_⟩,hd⟩
  intro r hr hrd
  rcases hr.lt_or_eq with h | hr
  · left
    by_contra hr1
    have hr0 : r ≠ 0 := fun he => (ne_of_gt (lt_trans _root_.zero_lt_one hp)) (by simpa [he] using hrd)
    have hrpos : 0<r := pos_iff_ne_zero.mpr hr0
    exact hmin r h ⟨lt_of_le_of_ne (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hrpos) (Ne.symm hr1),
      dvd_trans hrd hd⟩
  · exact Or.inr hr

theorem larger_prime (a : M) : ∃ p : M, IsPrime p ∧ a<p ∧ p≤factorial a+1 := by
  have hpos : 1<factorial a+1 := by simpa using factorial_pos a
  obtain ⟨p,hp,hd⟩ := prime_divisor _ hpos
  have hp0 : 0<p := lt_trans _root_.zero_lt_one hp.1
  refine ⟨p,hp,lt_of_not_ge ?_,FFL.FirstOrder.Arithmetic.le_of_dvd (by simp) hd⟩
  intro hle
  have hmod := FFL.FirstOrder.Arithmetic.mod_eq_zero_iff_dvd.mpr hd
  rw [FFL.FirstOrder.Arithmetic.mod_add_remove_left_of_dvd (dvd_factorial hp0 hle) hp0,
    FFL.FirstOrder.Arithmetic.mod_eq_self_of_lt hp.1] at hmod
  exact _root_.one_ne_zero hmod

theorem next_iff (p a : M) : nextGraph.val.Evalb ![p,a] ↔
    IsPrime p ∧ a<p ∧ ∀ r<p, a<r → ¬IsPrime r := by simp [nextGraph]

theorem next_existsUnique (a : M) : ∃! p : M, nextGraph.val.Evalb ![p,a] := by
  obtain ⟨p,hp,ha,_⟩ := larger_prime a
  let R : 𝚺₀.Semiformula M 1 := isPrime.rew Rew.emb
  have hd : 𝚺₁-Predicate (fun p : M => a<p ∧ IsPrime p) :=
    ⟨.mkSigma “p. &a<p ∧ !R.val p”,by intro v; simp [R]⟩
  obtain ⟨b,⟨hab,hb⟩,hm⟩ := InductionOnHierarchy.least_number 𝚺 1 hd (x := p) ⟨ha,hp⟩
  refine ⟨b,(next_iff _ _).mpr ⟨hb,hab,fun r hr har hrp => hm r hr ⟨har,hrp⟩⟩,?_⟩
  intro q hq
  obtain ⟨hqp,hqa,hqm⟩ := (next_iff _ _).mp hq
  rcases lt_trichotomy q b with hl | he | hl
  · exact (hm q hl ⟨hqa,hqp⟩).elim
  · exact he
  · exact (hqm b hl hab hb).elim

def nextPrime (a : M) : M := Classical.choose (next_existsUnique a).exists

@[simp] theorem nextGraph_eval (p a : M) : nextGraph.val.Evalb ![p,a] ↔ p=nextPrime a := by
  have h := Classical.choose_spec (next_existsUnique a).exists
  exact ⟨fun he => (next_existsUnique a).unique he h,fun hp => hp ▸ h⟩

def primesConstruction : PR.Construction M primesBlueprint where
  zero _ := 2
  succ _ _ h := nextPrime h
  zero_defined := .mk fun v => by simp [primesBlueprint]
  succ_defined := .mk fun v => by simp [primesBlueprint,Fin.isValue]

def primeAt (i : M) : M := primesConstruction.result ![] i

@[simp] theorem primeGraph_eval (p i : M) : primeGraph.val.Evalb ![p,i] ↔ p=primeAt i := by
  have hz : (fun _ : Fin 0 => i)=![] := Subsingleton.elim _ _
  simpa [primeAt,hz] using (primesConstruction (M := M)).result_defined_iff ![p,i]

@[simp] theorem prime_zero : primeAt (0:M)=2 := by simp [primeAt,primesConstruction]
@[simp] theorem prime_succ (i : M) : primeAt (i+1)=nextPrime (primeAt i) := by simp [primeAt,primesConstruction]

theorem primeAt_isPrime (i : M) : IsPrime (primeAt i) := by
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ i with rfl | ⟨i,rfl⟩
  · rw [prime_zero]
    exact ⟨by simp, fun d _ hd => FFL.FirstOrder.Arithmetic.eq_one_or_eq_of_dvd_of_prime
      FFL.FirstOrder.Arithmetic.two_prime hd⟩
  · rw [prime_succ]
    exact ((next_iff _ _).mp ((nextGraph_eval _ _).mpr rfl)).1

end Models

theorem isPrime_nat (p : ℕ) : IsPrime p ↔ p.Prime := by
  rw [IsPrime,Nat.prime_def]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun a ha => h a (FFL.FirstOrder.Arithmetic.le_of_dvd (lt_trans _root_.zero_lt_one hp) ha) ha⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun a _ ha => h a ha⟩

theorem primeAt_nat (i : ℕ) : primeAt i = Nat.nth Nat.Prime i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prime_succ,ih]
    symm
    apply (nextGraph_eval _ _).mp
    apply (next_iff _ _).mpr
    refine ⟨(isPrime_nat _).mpr (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _),
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i),?_⟩
    intro p hp hi hprime
    exact (not_le_of_gt hi) (Nat.le_nth_of_lt_nth_succ hp ((isPrime_nat _).mp hprime))

def primeLaws : ArithmeticSentence :=
  “(∀ i, ∃! p, !primeGraph.val p i) ∧ !primeGraph.val 2 0 ∧
    ∀ i a p, !primeGraph.val a i → (!primeGraph.val p (i+1) ↔ !nextGraph.val p a)”

theorem prime_PA : 𝗣𝗔 ⊢ primeLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,primeLaws]
  rintro i _ p rfl
  rfl

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
