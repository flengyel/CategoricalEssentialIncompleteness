/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimeDivisibilityPA
public import CategoricalEssentialIncompleteness.V46KleeneSubstitutionTablePA

/-! # The length and coordinates of a substituted compound

Kleene's Df7, clause 4 (§56, p. 277), keeps the operator and the number
of operands and substitutes separately in each operand. The product
construction has these coordinates at arbitrary internal indices. Its
zeroth coordinate is the operator, and the coordinates of all substituted
operands are positive when the inserted term has a positive code.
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
local instance operandCoordinatesSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance operandCoordinatesPeanoMinus : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem operandProduct_pos (e t k : M) : 0<operandProduct e t k := by
  induction k using ISigma1.sigma1_succ_induction
  · let R : 𝚺₁.Semiformula M 4 := operandGraph.rew Rew.emb
    exact ⟨.mkSigma “k. ∃ y, !R.val y k &e &t ∧ 0<y”,by intro v; simp [R]⟩
  case zero => rw [operandProduct_zero]; exact power_pos _ _ (by norm_num)
  case succ k ih =>
    rw [operandProduct_succ]
    exact mul_pos ih (power_pos _ _ (_root_.zero_lt_one.trans (primeAt_isPrime _).1))

def operandEntry (e t i : M) : M := if i=0 then coordinate 0 e else nth t (coordinate i e)

theorem coordinate_operandProduct (i e t k : M) :
    coordinate i (operandProduct e t k) = if i≤k then operandEntry e t i else 0 := by
  induction k using ISigma1.sigma1_succ_induction
  · let R : 𝚺₁.Semiformula M 4 := operandGraph.rew Rew.emb
    let A : 𝚺₁.Semiformula M 3 := componentGraph.rew Rew.emb
    let y := operandEntry e t i
    refine ⟨.mkSigma “k. ∃ v a, !R.val v k &e &t ∧ !A.val a &i v ∧
      ((&i≤k ∧ a=&y) ∨ (k<&i ∧ a=0))”,?_⟩
    intro v
    by_cases h : i≤v 0
    · simp [R,A,y,h,not_lt_of_ge h]
    · simp [R,A,y,h,lt_of_not_ge h]
  case zero =>
    have hw := coordinate_prime_power i (0:M) (coordinate 0 e)
    rw [prime_zero] at hw
    rw [operandProduct_zero,hw]
    by_cases h : i=0
    · subst i; simp [operandEntry]
    · have hle : ¬i≤0 := fun he => h (le_antisymm he (FFL.FirstOrder.Arithmetic.zero_le _))
      simp only [ite_eq_right h,ite_eq_right hle]
  case succ k ih =>
    rw [operandProduct_succ,coordinate_mul i (operandProduct_pos e t k)
      (power_pos _ _ (_root_.zero_lt_one.trans (primeAt_isPrime _).1)),ih,coordinate_prime_power]
    by_cases hle : i≤k
    · have hlt : i<k+1 := hle.trans_lt (lt_add_one k)
      simp only [ite_eq_left hle,ite_eq_left hlt.le,ite_eq_right hlt.ne,add_zero]
    · by_cases h : i=k+1
      · subst i
        have h0 : k+1≠0 := (show 0<k+1 by simp).ne'
        simp [hle,operandEntry,h0]
      · have hn : ¬i≤k+1 := fun he =>
          he.lt_or_eq.elim (fun hl => hle (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hl)) h
        simp only [ite_eq_right hle,ite_eq_right h,ite_eq_right hn,zero_add]

theorem coordinate_compoundValue (e t i : M) (hl : 0<length e) :
    coordinate i (compoundValue e t) = if i<length e then operandEntry e t i else 0 := by
  obtain ⟨k,hk⟩ := (FFL.FirstOrder.Arithmetic.zero_or_succ (length e)).resolve_left hl.ne'
  rw [compoundValue,hk,FFL.FirstOrder.Arithmetic.add_sub_self,coordinate_operandProduct]
  simp only [FFL.FirstOrder.Arithmetic.lt_succ_iff_le]

theorem length_of_support {d l : M} (hd : 0<d) (hs : ∀ i : M, coordinate i d ≠ 0 ↔ i<l) : length d=l := by
  have hl : l≤d := by
    rcases FFL.FirstOrder.Arithmetic.zero_or_succ l with rfl | ⟨j,rfl⟩
    · exact FFL.FirstOrder.Arithmetic.zero_le _
    · exact FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr (coordinate_index_lt hd ((hs j).mpr (lt_add_one j)))
  have h : ∀ k : M, (k≤l → count d k=k) ∧ (l≤k → count d k=l) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · let C : 𝚺₁.Semiformula M 3 := countGraph.rew Rew.emb
      exact ⟨.mkSigma “k. ∃ n, !C.val n k &d ∧ (k≤&l → n=k) ∧ (&l≤k → n=&l)”,by intro v; simp [C]⟩
    case zero => rw [count_zero]; exact ⟨fun _ => rfl,fun h => le_antisymm (FFL.FirstOrder.Arithmetic.zero_le _) h⟩
    case succ k ih =>
      rw [count_succ]
      by_cases hkl : k<l
      · rw [ite_eq_right ((hs k).mpr hkl),ih.1 hkl.le]
        exact ⟨fun _ => rfl,fun he => le_antisymm (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr hkl) he⟩
      · have hz : coordinate k d=0 := by
          by_contra hn
          exact hkl ((hs k).mp hn)
        rw [ite_eq_left hz,ih.2 (le_of_not_gt hkl)]
        exact ⟨fun he => (hkl (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mp he)).elim,fun _ => rfl⟩
  exact (h d).2 hl

theorem letter_pos {b : ℕ} (hb : 0<b) {e : M} (h : letter b e) : 0<e := by
  apply pos_iff_ne_zero.mpr
  rintro rfl
  obtain ⟨i,hi,h⟩ := h
  have h0 : i=0 := le_antisymm hi (FFL.FirstOrder.Arithmetic.zero_le _)
  rw [h0,Rules.symbolValue_zero] at h
  exact (by exact_mod_cast hb : 0<(b:M)).ne' h.symm

theorem term_pos {e : M} (ht : term e) : 0<e := by
  apply pos_iff_ne_zero.mpr
  rintro rfl
  have hz : length (0:M)=0 := count_zero _
  rcases (term_iff _).mp ht with h | h | ⟨_,⟨h,_⟩ | ⟨h,_⟩⟩
  · norm_num at h
  · exact (_root_.lt_irrefl _) (letter_pos (by decide : 0<25) h)
  · rw [hz] at h
    norm_num at h
  · rw [hz] at h
    exact (_root_.lt_irrefl _) h

theorem substitutionValue_pos (x t e : M) (ht : 0<t) : 0<substitutionValue x t e := by
  unfold substitutionValue stepValue
  split
  · exact ht
  · split
    · rename_i h
      rcases h with rfl | h
      · norm_num
      · exact letter_pos (by decide : 0<25) h
    · exact operandProduct_pos _ _ _

theorem length_compoundValue (e s : M) (hl : 0<length e)
    (hpos : ∀ i<length e, 0<operandEntry e s i) : length (compoundValue e s)=length e := by
  apply length_of_support (operandProduct_pos _ _ _)
  intro i
  change coordinate i (compoundValue e s) ≠ 0 ↔ i < length e
  rw [coordinate_compoundValue e s i hl]
  by_cases hi : i<length e
  · simp [hi,ne_of_gt (hpos i hi)]
  · simp [hi]

theorem substitutedCompound_length (x t e : M) (ht : term t) (he : 0<e)
    (hl : 0<length e) (hh : 0<coordinate 0 e) :
    length (compoundValue e (valueTable x t e)) = length e := by
  apply length_compoundValue e _ hl
  intro i _
  by_cases hi : i=0
  · simpa only [operandEntry,ite_eq_left hi] using hh
  · rw [operandEntry,ite_eq_right hi,substituted_operand x t e i he]
    exact substitutionValue_pos _ _ _ (term_pos ht)

theorem compoundValue_primeProduct (e s : M) (hl : 0<length e) :
    primeProduct (compoundValue e s) (length e) = compoundValue e s := by
  let d := compoundValue e s
  have h : ∀ j : M, j<length e → primeProduct d (j+1)=operandProduct e s j := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · let L : 𝚺₁.Semiformula M 2 := lengthGraph.rew Rew.emb
      let P : 𝚺₁.Semiformula M 3 := prefixGraph.rew Rew.emb
      let R : 𝚺₁.Semiformula M 4 := operandGraph.rew Rew.emb
      exact ⟨.mkSigma “j. ∃ l, !L.val l &e ∧ (j<l → ∃ p, !P.val p (j+1) &d ∧ !R.val p j &e &s)”,
        by intro v; simp [L,P,R]⟩
    case zero =>
      intro _
      have hc := coordinate_compoundValue e s 0 hl
      rw [ite_eq_left hl,operandEntry,ite_eq_left rfl] at hc
      rw [prefix_succ d 0,prefix_zero,prime_zero,one_mul,operandProduct_zero]
      exact congrArg (power (2:M)) hc
    case succ j ih =>
      intro hj
      have hj' : j<length e := (lt_add_one j).trans hj
      have hc := coordinate_compoundValue e s (j+1) hl
      rw [ite_eq_left hj,operandEntry,ite_eq_right ((show 0<j+1 by simp).ne')] at hc
      rw [prefix_succ d (j+1),ih hj',operandProduct_succ]
      exact congrArg (fun a => operandProduct e s j * power (primeAt (j+1)) a) hc
  obtain ⟨k,hk⟩ := (FFL.FirstOrder.Arithmetic.zero_or_succ (length e)).resolve_left hl.ne'
  have he := h k (by rw [hk]; exact lt_add_one k)
  calc
    primeProduct d (length e) = primeProduct d (k+1) := congrArg (primeProduct d) hk
    _ = operandProduct e s k := he
    _ = compoundValue e s := by rw [compoundValue,hk,FFL.FirstOrder.Arithmetic.add_sub_self]

theorem primeProduct_congr {a b l : M} (h : ∀ i<l, coordinate i a=coordinate i b) :
    primeProduct a l = primeProduct b l := by
  have hh : ∀ k : M, k≤l → primeProduct a k=primeProduct b k := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · let P : 𝚺₁.Semiformula M 3 := prefixGraph.rew Rew.emb
      exact ⟨.mkSigma “k. k≤&l → ∃ v, !P.val v k &a ∧ !P.val v k &b”,by intro v; simp [P]⟩
    case zero => simp
    case succ k ih =>
      intro hk
      have hlt := FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mp hk
      rw [prefix_succ a k,prefix_succ b k,ih hlt.le,h k hlt]
  exact hh l (le_refl _)

theorem substitutionValue_fields (x t e : M) (ht : term t) (he : 0<e) (hl : 0<length e)
    (hh : 0<coordinate 0 e) (hx : e≠x) (hc : ¬(e=21 ∨ letter 25 e)) :
    let d := substitutionValue x t e
    primeProduct d (length d)=d ∧ length d=length e ∧ coordinate 0 d=coordinate 0 e ∧
      ∀ i<length e, i≠0 → coordinate i d=substitutionValue x t (coordinate i e) := by
  dsimp only
  rw [substitutionValue_compound x t e hx hc]
  let s := valueTable x t e
  have hlen := substitutedCompound_length x t e ht he hl hh
  refine ⟨?_,hlen,?_,?_⟩
  · rw [hlen]
    exact compoundValue_primeProduct e s hl
  · rw [coordinate_compoundValue _ _ _ hl,ite_eq_left hl,operandEntry,ite_eq_left rfl]
  · intro i hi hi0
    rw [coordinate_compoundValue _ _ _ hl,ite_eq_left hi,operandEntry,ite_eq_right hi0]
    exact substituted_operand x t e i he

theorem substitutionValue_iff_tuple_fields (d x t e : M) (ht : term t) (he : 0<e) (hl : 0<length e)
    (hh : 0<coordinate 0 e) (hx : e≠x) (hc : ¬(e=21 ∨ letter 25 e)) :
    d=substitutionValue x t e ↔ primeProduct d (length d)=d ∧ length d=length e ∧
      coordinate 0 d=coordinate 0 e ∧ ∀ i<length e, i≠0 → coordinate i d=substitutionValue x t (coordinate i e) := by
  obtain ⟨hp,hlen,hhead,hargs⟩ := substitutionValue_fields x t e ht he hl hh hx hc
  constructor
  · rintro rfl
    exact ⟨hp,hlen,hhead,hargs⟩
  · rintro ⟨hd,hdlen,hdhead,hdargs⟩
    let w := substitutionValue x t e
    calc
      d = primeProduct d (length e) := by rw [←hdlen]; exact hd.symm
      _ = primeProduct w (length e) := by
        apply primeProduct_congr
        intro i hi
        by_cases h0 : i=0
        · subst i; exact hdhead.trans hhead.symm
        · exact (hdargs i hi h0).trans (hargs i hi h0).symm
      _ = w := by rw [←hlen]; exact hp

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
