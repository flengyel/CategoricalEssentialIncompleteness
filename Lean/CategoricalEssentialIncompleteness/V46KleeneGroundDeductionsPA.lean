/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneGroundSectionPA
public import CategoricalEssentialIncompleteness.V46KleeneIdentityContextsPA
public import CategoricalEssentialIncompleteness.V46KleeneDerivedEquationShapePA

/-! # Least deductions for ground tables

A row has the form `f(numeral b) = numeral r`, with the same letter `f`
for every row. Df9 and Df10 cannot produce a deduction from such
premises. At a fixed input the codes of the initial deductions increase
strictly with the output. The least-deduction convention of §57 thus
selects the least listed output, including in an inconsistent system.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance groundDeductionsISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def groundRows (z : M) : Prop := ∀ c, memberAt z c → ∃ b r, c=equation b r

theorem equation_well_formed (b r : M) : equationOK (equation b r) := by
  have hs := derives_system (least_computation b r).1.1
  exact (systemOK_power (equationNumber_pos _ _)).mp hs

theorem equation_injective {b r x y : M} (h : equation b r=equation x y) : b=x ∧ r=y := by
  have hl := congrArg (fun c : M => coordinate 1 (coordinate 1 c)) h
  have hr := congrArg (coordinate 2) h
  exact ⟨numeral_strictMono.injective (by simpa only [equation,equation_left,application_argument] using hl),
    numeral_strictMono.injective (by simpa only [equation,equation_right] using hr)⟩

private theorem equation_fixed (b r t v : M) (ht : term t) (hv : letter 25 v) :
    substitutionValue v t (equation b r)=equation b r := by
  let c := equation b r
  have hok := equation_well_formed b r
  have hl : length c=3 := equation_length (unaryApplicationNumber_pos _ _) (numeralValue_pos r)
  have hh : coordinate 0 c=15 := equation_head _ _
  have hcompound : compoundInput c :=
    ⟨.inr hok, by rw [hl]; norm_num, by rw [hl]; exact (primeProduct_three hh).trans hok.1,
      by rw [hh]; norm_num⟩
  have hs : substitutes c c t v := by
    apply (substitutes_compound_iff c c t v ht hv hcompound).mpr
    refine ⟨rfl,rfl,?_⟩
    intro i hi h0
    have h23 : (2:M)+1=3 := by norm_num
    rw [hl,←h23,FFL.FirstOrder.Arithmetic.lt_succ_iff_le] at hi
    rcases hi.lt_or_eq with h | rfl
    · obtain rfl := (lt_two_cases h).resolve_left h0
      change coordinate 1 (equationNumber _ _) = substitutionValue v t (coordinate 1 (equationNumber _ _))
      rw [equation_left,IdentitySystem.substitution_twoFields v t 29 _ hv ht (by norm_num) (by norm_num)
        (numeralValue_pos b),IdentitySystem.substitution_numeral v t b hv ht]
    · change coordinate 2 (equationNumber _ _) = substitutionValue v t (coordinate 2 (equationNumber _ _))
      rw [equation_right,IdentitySystem.substitution_numeral v t r hv ht]
  exact hs.2.2.2.symm

private theorem no_step_unary (c b r : M) : ¬unaryStep c (equation b r) := by
  rintro ⟨_,v,_,_,_,ho,_,_⟩
  exact ho.2.2 (equation_fixed b r 21 v ((term_iff _).mpr (.inl rfl)) ho.1)

private theorem no_step_binary (c b r u s : M) : ¬binaryStep c (equation b r) (equation u s) := by
  intro h
  exact IdentitySystem.no_numeral_application_context _ r u _ _ (by
    simpa only [equation,equation_left,equation_right] using h.2.2.2)

theorem derives_iff_initial {z : M} (hz : groundRows z) (w : M) :
    derives z w ↔ isInitial z w := by
  constructor
  · induction w using ISigma1.sigma1_order_induction
    · let D : 𝚷₁.Semiformula M 2 := deductionTest.pi.rew Rew.emb
      let I : 𝚺₁.Semiformula M 2 := initialTest.sigma.rew Rew.emb
      exact ⟨.mkSigma “w. !D.val w &z → !I.val &z w”,by intro v; simp [D,I]⟩
    case ind w ih =>
      intro hw
      rcases (derives_rule z w).mp hw with h | ⟨s,hs,⟨_,hu⟩,hd⟩ | ⟨s,hs,t,ht,⟨_,_,hb⟩,hds,hdt⟩
      · exact h
      · obtain ⟨b,r,hr⟩ := hz _ (ih s hs hd).1
        have hstep := hu.2
        rw [hr] at hstep
        exact (no_step_unary _ b r hstep).elim
      · obtain ⟨b,r,hr⟩ := hz _ (ih s hs hds).1
        obtain ⟨u,q,hq⟩ := hz _ (ih t ht hdt).1
        have hstep := hb.2
        rw [hr,hq] at hstep
        exact (no_step_binary _ b r u q hstep).elim
  · exact fun hi => (derives_iff z w).mpr (.inl hi)

private theorem member_finalEquation {z : M} (hz : systemOK z) : memberAt z (finalEquation z) := by
  refine ⟨hz,length z-1,?_,rfl⟩
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ (length z) with h | ⟨k,h⟩
  · exact (hz.2.1.ne' h).elim
  · rw [h,FFL.FirstOrder.Arithmetic.add_sub_self]
    exact lt_add_one k

private theorem principal_ground {z : M} (hz : groundRows z) (hs : systemOK z) : principalFunction z=29 := by
  obtain ⟨b,r,h⟩ := hz _ (member_finalEquation hs)
  rw [principalFunction,h,equation,equation_left,application_head]

theorem accepted_iff_row {z : M} (hz : groundRows z) (x w : M) :
    accepted z x w ↔ ∃ r, memberAt z (equation x r) ∧ w=program x r := by
  constructor
  · rintro ⟨hd,hc⟩
    have hi := (derives_iff_initial hz w).mp hd
    obtain ⟨b,r,hr⟩ := hz _ hi.1
    have hp := principal_ground hz hi.1.1
    have he := hc.2.1
    rw [hr,hp] at he
    have h : equation b r=equation x r := by
      simpa only [equation,equation_right,Rules.expectedEquation,unaryApplicationNumber] using he
    obtain ⟨hb,_⟩ := equation_injective h
    subst b
    exact ⟨r,hr ▸ hi.1,hi.2.trans (congrArg (power 2) hr)⟩
  · rintro ⟨r,hm,rfl⟩
    have hp := principal_ground hz hm.1
    have hd := (derives_iff_initial hz (program x r)).mpr ((isInitial_power z _).mpr hm)
    refine ⟨hd,?_,?_,?_⟩
    · rw [hp]
      exact ⟨0,FFL.FirstOrder.Arithmetic.zero_le _,(Rules.symbolValue_zero _ _).symm⟩
    · rw [program,coordinate_zero_power,hp]
      change equationNumber _ _=Rules.expectedEquation 29 x (coordinate 2 (equationNumber _ _))
      rw [equation_right]
      rfl
    · rw [program,coordinate_zero_power,equation,equation_right]
      exact ⟨r,FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr (numeral_lower r),rfl⟩

private theorem power_increases {b : M} (hb : 1<b) : StrictMono (power b) := by
  intro i j hij
  obtain ⟨k,hk⟩ := exists_add_of_le (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr hij)
  have hpos : 0<b := _root_.zero_lt_one.trans hb
  have hs : power b i<power b (i+1) := by
    rw [power_succ]
    exact lt_mul_of_one_lt_right (power_pos _ _ hpos) hb
  rw [hk,power_add]
  exact hs.trans_le (le_mul_of_one_le_right (power_pos _ _ hpos).le
    (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp (power_pos _ _ hpos)))

theorem program_increases (x : M) : StrictMono (program x) := by
  intro v r h
  apply power_increases (by norm_num : (1:M)<2)
  apply mul_lt_mul_of_pos_left _ (mul_pos (power_pos _ _ (by norm_num : (0:M)<2))
    (power_pos _ _ (by norm_num : (0:M)<3)))
  exact power_increases (by norm_num : (1:M)<5) (numeral_strictMono h)

theorem graph_iff_least_row {z : M} (hz : groundRows z) (x y : M) :
    computationGraph.val.Evalb ![z,x,y] ↔
      memberAt z (equation x y) ∧ ∀ r, memberAt z (equation x r) → y≤r := by
  rw [computationGraph_eval]
  constructor
  · rintro ⟨w,hw,ho⟩
    obtain ⟨v,hv,he⟩ := (accepted_iff_row hz x w).mp hw.1
    have hy := (principalConclusion_output hw.1.2 y).mp ho
    rw [he,program,coordinate_zero_power,equation,equation_right] at hy
    obtain rfl := numeral_strictMono.injective hy
    refine ⟨hv,?_⟩
    intro r hr
    apply le_of_not_gt
    intro h
    apply hw.2 (program x r) ((program_increases x h).trans_eq he.symm)
    exact (accepted_iff_row hz x _).mpr ⟨r,hr,rfl⟩
  · rintro ⟨hy,hmin⟩
    have ha := (accepted_iff_row hz x _).mpr ⟨y,hy,rfl⟩
    refine ⟨program x y,⟨ha,?_⟩,(principalConclusion_output ha.2 y).mpr ?_⟩
    · intro w hw hacc
      obtain ⟨r,hr,rfl⟩ := (accepted_iff_row hz x w).mp hacc
      exact (not_le_of_gt hw) ((program_increases x).monotone (hmin r hr))
    · rw [program,coordinate_zero_power,equation,equation_right]

theorem graph_empty_of_malformed {z : M} (hz : ¬systemOK z) (x y : M) :
    ¬computationGraph.val.Evalb ![z,x,y] := by
  rintro h
  obtain ⟨_,hw,_⟩ := (computationGraph_eval z x y).mp h
  exact hz (derives_system hw.1.1)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
