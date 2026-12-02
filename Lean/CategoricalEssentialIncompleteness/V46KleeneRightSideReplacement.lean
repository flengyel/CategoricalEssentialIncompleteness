/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneIdentityContextsPA
public import CategoricalEssentialIncompleteness.V46KleeneDeductionFixedPointPA
public import CategoricalEssentialIncompleteness.V46KleeneSingletonSystemPA

/-! # The bound on a context in Kleene's second inference rule

In Df10 a numerical application in the right side of a closed equation is
replaced by its numerical value. The context is formed by marking the chosen
occurrence or occurrences with the variable numbered 25. Its code is smaller
than the closed premise. This follows from the coordinatewise monotonicity of
prime-power tuple codes under substitution of a term larger than the variable.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightSideReplacement
open KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem power_le {p a b : M} (hp : 0<p) (hab : a≤b) : power p a≤power p b := by
  obtain ⟨k,hk⟩ := exists_add_of_le hab
  rw [hk,power_add]
  exact le_mul_of_one_le_right (power_pos _ _ hp).le
    (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp (power_pos _ _ hp))

theorem primeProduct_le {a b l : M} (h : ∀ i<l, coordinate i a≤coordinate i b) :
    primeProduct a l ≤ primeProduct b l := by
  have hh : ∀ k : M, k≤l → primeProduct a k≤primeProduct b k := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · let P : 𝚺₁.Semiformula M 3 := prefixGraph.rew Rew.emb
      exact ⟨.mkSigma “k. k≤&l → ∃ v w, !P.val v k &a ∧ !P.val w k &b ∧ v≤w”,
        by intro v; simp [P]⟩
    case zero => simp
    case succ k ih =>
      intro hk
      have hlt := FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mp hk
      rw [prefix_succ a k,prefix_succ b k]
      have hp : 0<primeAt k := _root_.zero_lt_one.trans (primeAt_isPrime k).1
      exact mul_le_mul (ih hlt.le) (power_le hp (h k hlt))
        (power_pos _ _ hp).le (prefix_pos _ _).le
  exact hh l le_rfl

private theorem function_head_gt {f : M} (hf : letter 29 f) : (27 : M)<f := by
  rcases IdentitySystem.letter_base_or_gt_subscript hf with h | h
  · rw [h]
    norm_num
  · exact h

theorem term_le_substitution (x t : M) (ht : term t) (hxt : x≤t) (u : M) :
    term u → u≤substitutionValue x t u := by
  induction u using ISigma1.sigma1_order_induction
  · let T : 𝚷₁.Semiformula M 1 := termGraph.pi.rew Rew.emb
    let S : 𝚺₁.Semiformula M 4 := substitutionValueGraph.rew Rew.emb
    refine ⟨.mkSigma “u. !T.val u → ∃ v, !S.val v u &x &t ∧ u≤v”,?_⟩
    intro v
    have ht' : (Semiformula.Eval v Empty.elim) termGraph.pi.val ↔ term (v 0) := by
      simpa only [← Matrix.fun_eq_vec_one v] using term_pi (v 0)
    simp [T,S,ht']
  case ind u ih =>
    intro hu
    by_cases he : u=x
    · rw [he,substitutionValue_self]
      exact hxt
    by_cases hatom : u=21 ∨ letter 25 u
    · exact (substitutionValue_atom x t u he hatom).symm.le
    rcases (term_iff u).mp hu with h0 | hv | ⟨hcanon,hshape⟩
    · exact (hatom (.inl h0)).elim
    · exact (hatom (.inr hv)).elim
    have hc : compoundInput u := by
      rcases hshape with ⟨hl,hh,_,_⟩ | ⟨hl,hf,_⟩
      · refine ⟨.inl hu,?_,hcanon,?_⟩
        · rw [hl]
          norm_num
        · rw [hh]
          norm_num
      · exact ⟨.inl hu,hl,hcanon,(function_head_gt hf).ne'⟩
    have hh : 0<coordinate 0 u := pos_iff_ne_zero.mpr (coordinate_ne_zero_of_tuple hcanon hc.2.1)
    obtain ⟨hcanon',hl',hh',args⟩ := substitutionValue_fields x t u ht (term_pos hu)
      hc.2.1 hh he hatom
    calc
      u = primeProduct u (length u) := hcanon.symm
      _ ≤ primeProduct (substitutionValue x t u) (length u) := by
        apply primeProduct_le
        intro j hj
        by_cases hzero : j=0
        · subst j
          exact hh'.symm.le
        · rw [args j hj hzero]
          exact ih _ (coordinate_lt (term_pos hu) j) (compound_operand_term hc hj hzero)
      _ = substitutionValue x t u := by
        rw [←hl']
        exact hcanon'

theorem application_gt_variable {l : M} (hl : numericalApp l) (ht : term l) : (25 : M)<l :=
  (show (25 : M)<27 by norm_num).trans ((function_head_gt hl.2.2.1).trans (coordinate_lt (term_pos ht) 0))

/-- A context whose instance is the premise's right side meets the strict bound in Df10. -/
theorem context_lt_premise {d e u : M} (hd : equationOK d) (he : numericalEq e) (hu : term u)
    (hplug : substitutionValue 25 (coordinate 1 e) u=coordinate 2 d) : u<d := by
  have hs := term_le_substitution 25 (coordinate 1 e) he.1.2.1
    (application_gt_variable he.2.1 he.1.2.1).le u hu
  rw [hplug] at hs
  exact hs.trans_lt (coordinate_lt (equationOK_pos hd) 2)

/-- A marked right side gives Df10 with its original prime-power code. -/
theorem binaryStep_iff (c d e : M) : binaryStep c d e ↔
    numericalEq e ∧ closedEq d ∧ c=equationNumber (coordinate 1 d) (coordinate 2 c) ∧
      ∃ u : M, term u ∧ occurs u 25 ∧
        substitutionValue 25 (coordinate 1 e) u=coordinate 2 d ∧
        substitutionValue 25 (coordinate 2 e) u=coordinate 2 c := by
  rw [binaryStep_values]
  constructor
  · rintro ⟨he,hd,hc,u,_,hu,ho,h1,h2⟩
    exact ⟨he,hd,hc,u,hu,ho,h1,h2⟩
  · rintro ⟨he,hd,hc,u,hu,ho,h1,h2⟩
    exact ⟨he,hd,hc,u,context_lt_premise hd.1 he hu h1,hu,ho,h1,h2⟩

private theorem deductionCoordinate (i c s t : M) : coordinate i (deductionNumber c s t)=
    ((if i=0 then c else 0)+(if i=1 then s else 0))+(if i=2 then t else 0) := by
  have h2 := coordinate_prime_power i (2:M) t
  rw [primeAt_two] at h2
  have he : deductionNumber c s t=unaryApplicationNumber c s*power 5 t := by
    rw [deductionNumber,unaryApplicationNumber,mul_assoc]
  rw [he,coordinate_mul i (unaryApplicationNumber_pos c s) (power_pos 5 t (by norm_num)),
    coordinate_unaryApplicationNumber,h2]

theorem derive_binary {z s t c : M} (hs : derives z s) (ht : derives z t)
    (hc : binaryStep c (coordinate 0 s) (coordinate 0 t)) : derives z (deductionNumber c s t) := by
  have h0 : coordinate 0 (deductionNumber c s t)=c := by rw [deductionCoordinate]; norm_num
  have h1 : coordinate 1 (deductionNumber c s t)=s := by rw [deductionCoordinate]; norm_num
  have h2 : coordinate 2 (deductionNumber c s t)=t := by rw [deductionCoordinate]; norm_num
  apply (derives_iff z _).mpr
  right
  right
  rw [h1,h2]
  refine ⟨?_,hs,ht⟩
  unfold binaryNode
  rw [h0]
  exact ⟨rfl,hc⟩

/-- Replace the entire right side of a closed equation by the result of a numerical call. -/
theorem replace_whole_right (d e : M) (hd : closedEq d) (he : numericalEq e)
    (hcall : coordinate 2 d=coordinate 1 e) :
    binaryStep (equationNumber (coordinate 1 d) (coordinate 2 e)) d e := by
  have hv : letter 25 (25 : M) := ⟨0,FFL.FirstOrder.Arithmetic.zero_le _,(Rules.symbolValue_zero _ _).symm⟩
  have hterm : term (25 : M) := (term_iff _).mpr (.inr (.inl hv))
  have ho : occurs (25 : M) 25 :=
    ⟨hv,.inl hterm,by rw [substitutionValue_self]; norm_num⟩
  apply (binaryStep_iff _ _ _).mpr
  rw [equation_right]
  exact ⟨he,hd,rfl,25,hterm,ho,(substitutionValue_self _ _).trans hcall.symm,substitutionValue_self _ _⟩

end Models

def boundSentence (T : 𝚫₁.Semisentence 1) (S : 𝚺₁.Semisentence 4) : ArithmeticSentence :=
  “∀ x t u v, !T.sigma.val t → x≤t → !T.sigma.val u → !S.val v u x t → u≤v”

private theorem boundSentence_eval (T : 𝚫₁.Semisentence 1) (S : 𝚺₁.Semisentence 4)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : M↓[ℒₒᵣ] ⊧ boundSentence T S ↔
      ∀ x t u v : M, T.sigma.val.Evalb ![t] → x≤t → T.sigma.val.Evalb ![u] →
        S.val.Evalb ![v,u,x,t] → u≤v := by simp [models_iff,boundSentence]

theorem bound_PA : 𝗣𝗔 ⊢ boundSentence termGraph substitutionValueGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  apply (boundSentence_eval _ _).mpr
  intro x t u v ht hxt hu hv
  rw [substitutionValueGraph_eval] at hv
  rw [hv]
  exact term_le_substitution x t ((term_sigma _).mp ht) hxt u ((term_sigma _).mp hu)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightSideReplacement
