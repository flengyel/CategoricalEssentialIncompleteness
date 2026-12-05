/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneCompoundSubstitutionPA

/-! # The two-field application and three-field equation

Kleene's unary function application has Gödel number `2^f * 3^a`.
An equation has number `2^15 * 3^l * 5^r`. The length in §45 counts
their nonzero fields, including when a field is an internal number.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def unaryApplicationNumber (f a : M) : M := power 2 f*power 3 a

theorem unaryApplicationNumber_pos (f a : M) : 0<unaryApplicationNumber f a :=
  mul_pos (power_pos 2 f (by norm_num)) (power_pos 3 a (by norm_num))

theorem equationNumber_pos (l r : M) : 0<equationNumber l r :=
  mul_pos (mul_pos (power_pos 2 15 (by norm_num)) (power_pos 3 l (by norm_num))) (power_pos 5 r (by norm_num))

theorem coordinate_unaryApplicationNumber (i f a : M) : coordinate i (unaryApplicationNumber f a)=
    (if i=0 then f else 0) + (if i=1 then a else 0) := by
  have h0 := coordinate_prime_power i (0:M) f
  have h1 := coordinate_prime_power i (1:M) a
  rw [prime_zero] at h0
  rw [primeAt_one] at h1
  rw [unaryApplicationNumber,coordinate_mul i (power_pos 2 f (by norm_num)) (power_pos 3 a (by norm_num)),h0,h1]

theorem coordinate_equationNumber (i l r : M) : coordinate i (equationNumber l r)=
    ((if i=0 then 15 else 0) + (if i=1 then l else 0)) + (if i=2 then r else 0) := by
  have h2 := coordinate_prime_power i (2:M) r
  rw [primeAt_two] at h2
  change coordinate i (unaryApplicationNumber 15 l*power 5 r)=_
  rw [coordinate_mul i (unaryApplicationNumber_pos 15 l) (power_pos 5 r (by norm_num)),coordinate_unaryApplicationNumber,h2]

theorem application_head (f a : M) : coordinate 0 (unaryApplicationNumber f a)=f := by
  rw [coordinate_unaryApplicationNumber]
  norm_num

theorem application_argument (f a : M) : coordinate 1 (unaryApplicationNumber f a)=a := by
  rw [coordinate_unaryApplicationNumber]
  norm_num

theorem equation_head (l r : M) : coordinate 0 (equationNumber l r)=15 := by
  rw [coordinate_equationNumber]
  norm_num

theorem equation_left (l r : M) : coordinate 1 (equationNumber l r)=l := by
  rw [coordinate_equationNumber]
  norm_num

theorem equation_right (l r : M) : coordinate 2 (equationNumber l r)=r := by
  rw [coordinate_equationNumber]
  norm_num

theorem lt_two_cases {i : M} (h : i<2) : i=0 ∨ i=1 := by
  apply FFL.FirstOrder.Arithmetic.le_one_iff_eq_zero_or_one.mp
  apply FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp
  simpa only [one_add_one_eq_two] using h

private theorem lt_three_cases {i : M} (h : i<3) : i=0 ∨ i=1 ∨ i=2 := by
  have h23 : (2:M)+1=3 := by norm_num
  have hle : i≤2 := FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp (by simpa only [h23] using h)
  rcases hle.lt_or_eq with hl | he
  · exact (lt_two_cases hl).imp_right Or.inl
  · exact .inr (.inr he)

theorem application_length {f a : M} (hf : 0<f) (ha : 0<a) : length (unaryApplicationNumber f a)=2 := by
  apply length_of_support (d := unaryApplicationNumber f a) (unaryApplicationNumber_pos f a)
  intro i
  constructor
  · intro h
    by_contra hn
    have h0 : i≠0 := fun hi => hn (by rw [hi]; norm_num)
    have h1 : i≠1 := fun hi => hn (by rw [hi]; norm_num)
    exact h (by rw [coordinate_unaryApplicationNumber,ite_eq_right h0,ite_eq_right h1,zero_add])
  · intro h
    rcases lt_two_cases h with rfl | rfl
    · rw [application_head]; exact hf.ne'
    · rw [application_argument]; exact ha.ne'

theorem equation_length {l r : M} (hl : 0<l) (hr : 0<r) : length (equationNumber l r)=3 := by
  apply length_of_support (d := equationNumber l r) (equationNumber_pos l r)
  intro i
  constructor
  · intro h
    by_contra hn
    have h0 : i≠0 := fun hi => hn (by rw [hi]; norm_num)
    have h1 : i≠1 := fun hi => hn (by rw [hi]; norm_num)
    have h2 : i≠2 := fun hi => hn (by rw [hi]; norm_num)
    exact h (by rw [coordinate_equationNumber,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,zero_add,zero_add])
  · intro h
    rcases lt_three_cases h with rfl | rfl | rfl
    · rw [equation_head]; norm_num
    · rw [equation_left]; exact hl.ne'
    · rw [equation_right]; exact hr.ne'

theorem primeProduct_two (z : M) : primeProduct z 2=unaryApplicationNumber (coordinate 0 z) (coordinate 1 z) := by
  have h0 : primeProduct z 1=power 2 (coordinate 0 z) := by
    simpa only [zero_add,prefix_zero,prime_zero,one_mul] using prefix_succ z (0:M)
  simpa only [one_add_one_eq_two,h0,primeAt_one,unaryApplicationNumber] using prefix_succ z (1:M)

theorem primeProduct_three {z : M} (h : coordinate 0 z=15) :
    primeProduct z 3=equationNumber (coordinate 1 z) (coordinate 2 z) := by
  have h23 : (2:M)+1=3 := by norm_num
  simpa only [h23,primeProduct_two,unaryApplicationNumber,h,primeAt_two,equationNumber] using prefix_succ z (2:M)

theorem numeralValue_pos (n : M) : 0<numeralValue n := by
  have hz : 0<numeralValue (0:M) := by rw [numeral_zero]; norm_num
  exact hz.trans_le (numeral_strictMono.monotone (FFL.FirstOrder.Arithmetic.zero_le _))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
