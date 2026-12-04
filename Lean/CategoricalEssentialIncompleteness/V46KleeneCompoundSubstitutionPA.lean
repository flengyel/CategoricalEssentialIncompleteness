/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimeFactorizationPA
public import CategoricalEssentialIncompleteness.V46KleeneOperandCoordinatesPA
public import CategoricalEssentialIncompleteness.V46KleeneUnaryInferencePA

/-! # The compound clause of Df7

Kleene's compound clause on p. 277 starts with a tuple whose head differs
from the subscript symbol. The arithmetic length counts the nonzero prime
coordinates (§45, no. 20). For a tuple of positive entries those coordinates
fill an initial segment. This identifies an arbitrary candidate output from
its length, unchanged head and substituted operands.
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
local instance compoundSubstitutionSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance compoundSubstitutionPeanoMinus : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem count_le_index (e k : M) : count e k≤k := by
  induction k using ISigma1.sigma1_succ_induction
  · let C : 𝚺₁.Semiformula M 3 := countGraph.rew Rew.emb
    exact ⟨.mkSigma “k. ∃ n, !C.val n k &e ∧ n≤k”,by intro v; simp [C]⟩
  case zero => simp
  case succ k ih =>
    rw [count_succ]
    split
    · exact ih.trans (lt_add_one _).le
    · exact add_le_add_left ih 1

private theorem count_missing (e i k : M) (hi : coordinate i e=0) (hk : i<k) : count e k<k := by
  have h : ∀ j : M, i<j → count e j<j := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · let C : 𝚺₁.Semiformula M 3 := countGraph.rew Rew.emb
      exact ⟨.mkSigma “j. &i<j → ∃ n, !C.val n j &e ∧ n<j”,by intro v; simp [C]⟩
    case zero => simp
    case succ j ih =>
      intro hj
      rcases lt_or_eq_of_le (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hj) with hl | rfl
      · rw [count_succ]
        split
        · exact (ih hl).trans (lt_add_one _)
        · exact add_lt_add_left (ih hl) 1
      · rw [count_succ,ite_eq_left hi]
        exact (count_le_index _ _).trans_lt (lt_add_one _)
  exact h k hk

private theorem count_zero_tail {e l : M} (ht : ∀ i : M, l≤i → coordinate i e=0) (k : M) :
    count e (l+k)=count e l := by
  induction k using ISigma1.sigma1_succ_induction
  · let C : 𝚺₁.Semiformula M 3 := countGraph.rew Rew.emb
    exact ⟨.mkSigma “k. ∃ n, !C.val n (&l+k) &e ∧ !C.val n &l &e”,by intro v; simp [C]⟩
  case zero => rw [add_zero]
  case succ k ih =>
    rw [←add_assoc,count_succ,ite_eq_left (ht _ (show l≤l+k from le_self_add)),ih]

theorem coordinate_ne_zero_of_tuple {e : M} (he : primeProduct e (length e)=e) {i : M}
    (hi : i<length e) : coordinate i e≠0 := by
  have ht (j : M) (hj : length e≤j) : coordinate j e=0 := by
    calc
      coordinate j e = coordinate j (primeProduct e (length e)) := congrArg (coordinate j) he.symm
      _ = 0 := by rw [coordinate_primeProduct,ite_eq_right (not_lt_of_ge hj)]
  obtain ⟨k,hk⟩ := exists_add_of_le (count_le_index e e)
  have hc : length e=count e (length e) := by
    calc
      count e e = count e (length e+k) := congrArg (count e) hk
      _ = count e (length e) := count_zero_tail ht k
  intro h0
  exact (count_missing e i (length e) h0 hi).ne' hc

private theorem coordinate_zero_of_odd {n : M} (hn : 0<n) (ho : ¬(2:M)∣n) : coordinate 0 n=0 := by
  apply (exponent_existsUnique (2:M) n (by norm_num)).unique
  · simpa only [prime_zero] using coordinate_spec (0:M) n
  · exact (exponentGraph_eval _ _ _).mpr (.inr ⟨hn,n,by rw [power_zero,one_mul],ho⟩)

private theorem odd_symbol_zero (n : ℕ) (hn : 0<n) (ho : ¬(2:ℕ)∣n) : coordinate 0 (n:M)=0 :=
  coordinate_zero_of_odd (by exact_mod_cast hn) (fun h => ho ((dvd_natCast n 2 (by decide)).mp h))

theorem variable_head {e : M} (h : letter 25 e) : coordinate 0 e=0 ∨ coordinate 0 e=27 := by
  obtain ⟨i,_,hi⟩ := h
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ i with rfl | ⟨j,rfl⟩
  · left
    rw [hi,Rules.symbolValue_zero]
    exact odd_symbol_zero 25 (by decide) (by decide)
  · right
    rw [hi,Rules.symbolValue_succ,coordinate_mul 0 (power_pos (2:M) 27 (by norm_num))
      (power_pos (3:M) _ (by norm_num))]
    have ha := coordinate_prime_power (0:M) 0 (27:M)
    rw [prime_zero,ite_eq_left rfl] at ha
    have hb (k : M) : coordinate 0 (power 3 k)=0 :=
      coordinate_zero_of_odd (power_pos (3:M) k (by norm_num))
        (not_dvd_power 2 3 k (natPrime_cast 2 (by decide)) (fun h => (by decide : ¬(2:ℕ)∣3) ((dvd_natCast 3 2 (by decide)).mp h)))
    rw [ha,hb,add_zero]

theorem substitutionValue_iff_fields (d x t e : M) (ht : term t) (he : 0<e) (hl : 0<length e)
    (hh : 0<coordinate 0 e) (hx : e≠x) (hc : ¬(e=23 ∨ letter 25 e)) :
    d=substitutionValue x t e ↔ length d=length e ∧ coordinate 0 d=coordinate 0 e ∧
      ∀ i<length e, i≠0 → coordinate i d=substitutionValue x t (coordinate i e) := by
  rw [substitutionValue_iff_tuple_fields d x t e ht he hl hh hx hc]
  constructor
  · exact And.right
  · intro hg
    obtain ⟨hdlen,hdhead,hdargs⟩ := hg
    have hhead : 0<coordinate 0 d := hh.trans_eq hdhead.symm
    have hdz : 0<d := pos_iff_ne_zero.mpr fun h => hhead.ne' (by rw [h]; exact coordinate_at_zero _)
    refine ⟨primeProduct_full hdz ?_,hdlen,hdhead,hdargs⟩
    intro i hi
    rw [hdlen] at hi
    by_cases h0 : i=0
    · subst i; exact hhead.ne'
    · rw [hdargs i hi h0]
      exact (substitutionValue_pos x t _ (term_pos ht)).ne'

def compoundInput (e : M) : Prop :=
  (term e ∨ equationOK e) ∧ 0<length e ∧ primeProduct e (length e)=e ∧ coordinate 0 e≠27

theorem substitutes_compound_iff (d e t x : M) (ht : term t) (hx : letter 25 x) (hc : compoundInput e) :
    substitutes d e t x ↔ length d=length e ∧ coordinate 0 d=coordinate 0 e ∧
      ∀ i<length e, i≠0 → coordinate i d=substitutionValue x t (coordinate i e) := by
  obtain ⟨htype,hl,hcanon,hsub⟩ := hc
  have he : 0<e := (prefix_pos e (length e)).trans_eq hcanon
  have hhead : 0<coordinate 0 e := pos_iff_ne_zero.mpr (coordinate_ne_zero_of_tuple hcanon hl)
  have hnvar : ¬letter 25 e := fun h => (variable_head h).elim hhead.ne' hsub
  have hne : e≠x := fun h => hnvar (h.symm ▸ hx)
  have hn : ¬(e=23 ∨ letter 25 e) := by
    rintro (h | h)
    · exact hhead.ne' (by rw [h]; exact odd_symbol_zero 23 (by decide) (by decide))
    · exact hnvar h
  have hs : substitutes d e t x ↔ d=substitutionValue x t e :=
    ⟨fun h => h.2.2.2,fun h => ⟨ht,hx,htype,h⟩⟩
  exact hs.trans (substitutionValue_iff_fields d x t e ht he hl hhead hne hn)

private theorem prime_cast {p : ℕ} (hp : p.Prime) : IsPrime (p:M) :=
  ⟨by exact_mod_cast hp.one_lt,fun _ _ hd => FFL.FirstOrder.Arithmetic.eq_one_or_eq_of_dvd_of_prime (natPrime_cast p hp) hd⟩

theorem primeAt_one : primeAt (1:M)=3 := by
  have hs : (2:M)+1=3 := by norm_num
  have h : nextGraph.val.Evalb ![(3:M),2] := by
    apply (next_iff _ _).mpr
    refine ⟨prime_cast (p := 3) (by decide),by norm_num,?_⟩
    intro r hr h2 _
    exact (not_le_of_gt hr) (by simpa only [hs] using FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr h2)
  have hn := (nextGraph_eval _ _).mp h
  simpa only [zero_add,prime_zero,←hn] using prime_succ (0:M)

theorem primeAt_two : primeAt (2:M)=5 := by
  have h34 : (3:M)+1=4 := by norm_num
  have h45 : (4:M)+1=5 := by norm_num
  have h : nextGraph.val.Evalb ![(5:M),3] := by
    apply (next_iff _ _).mpr
    refine ⟨prime_cast (p := 5) (by decide),by norm_num,?_⟩
    intro r hr h3 hp
    have hl : 4≤r := by simpa only [h34] using FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr h3
    have hu : r≤4 := FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp (by simpa only [h45] using hr)
    have he := le_antisymm hu hl
    rw [he] at hp
    rcases hp.2 2 (by norm_num) (show (2:M)∣4 from ⟨2,by norm_num⟩) with hn | hn <;> norm_num at hn
  have hn := (nextGraph_eval _ _).mp h
  simpa only [one_add_one_eq_two,primeAt_one,←hn] using prime_succ (1:M)

private theorem equation_other_coordinates {i : M} (l r : M) (h0 : i≠0) (h1 : i≠1) (h2 : i≠2) :
    coordinate i (equationNumber l r)=0 := by
  have a := coordinate_prime_power i (0:M) (15:M)
  have b := coordinate_prime_power i (1:M) l
  have c := coordinate_prime_power i (2:M) r
  rw [prime_zero,ite_eq_right h0] at a
  rw [primeAt_one,ite_eq_right h1] at b
  rw [primeAt_two,ite_eq_right h2] at c
  have ha := power_pos (2:M) 15 (by norm_num)
  have hb := power_pos (3:M) l (by norm_num)
  have hc := power_pos (5:M) r (by norm_num)
  rw [equationNumber,coordinate_mul i (mul_pos ha hb) hc,coordinate_mul i ha hb,a,b,c,zero_add,zero_add]

theorem compound_operand_term {e : M} (hc : compoundInput e) {i : M} (hi : i<length e) (h0 : i≠0) :
    term (coordinate i e) := by
  obtain ⟨htype,hl,hcanon,hsub⟩ := hc
  have hhead := coordinate_ne_zero_of_tuple hcanon hl
  rcases htype with ht | hq
  · rcases (term_iff _).mp ht with he | he | ⟨_,⟨hlen,_,_,ha⟩ | ⟨_,_,ha⟩⟩
    · exact (hhead (by rw [he]; exact odd_symbol_zero 23 (by decide) (by decide))).elim
    · exact ((variable_head he).elim hhead hsub).elim
    · rw [hlen] at hi
      have hle : i≤1 := FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp (by simpa only [one_add_one_eq_two] using hi)
      have h1 := (FFL.FirstOrder.Arithmetic.le_one_iff_eq_zero_or_one.mp hle).resolve_left h0
      rw [h1]
      exact ha
    · exact ((ha i hi).resolve_left h0).2
  · by_cases h1 : i=1
    · rw [h1]; exact hq.2.1
    by_cases h2 : i=2
    · rw [h2]; exact hq.2.2
    have hn := coordinate_ne_zero_of_tuple hcanon hi
    exact (hn ((congrArg (coordinate i) hq.1.symm).trans (equation_other_coordinates _ _ h0 h1 h2))).elim

theorem substitutes_clause_four (d e t x : M) (ht : term t) (hx : letter 25 x) (hc : compoundInput e) :
    substitutes d e t x ↔ length d=length e ∧ coordinate 0 d=coordinate 0 e ∧
      ∀ i<length e, i≠0 → substitutes (coordinate i d) (coordinate i e) t x := by
  rw [substitutes_compound_iff d e t x ht hx hc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i hi h0
    exact ⟨ht,hx,Or.inl (compound_operand_term hc hi h0),h i hi h0⟩
  · intro h i hi h0
    exact (h i hi h0).2.2.2

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
