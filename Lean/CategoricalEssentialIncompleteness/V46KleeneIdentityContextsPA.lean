/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationTuplePA
public import CategoricalEssentialIncompleteness.V46KleeneBinaryInferencePA

/-! # Substitution into a context whose result is a numeral

For Kleene's equational system f(a) = a, a Df10 inference would require a
term containing the variable a to become a numeral after substitution of a
numerical application of f for a. Df7 excludes every such context, including
terms whose codes belong to a nonstandard model of PA.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
namespace IdentitySystem
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

local instance contextISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

/-- The two-field constructor used for a successor term, a unary application
and a Df12 deduction with one premise. -/
abbrev twoFields (h t : M) : M := unaryApplicationNumber h t

private theorem twoFields_of_length_two {e : M} (hl : length e = 2)
    (hc : primeProduct e (length e) = e) :
    e = twoFields (coordinate 0 e) (coordinate 1 e) := by
  rw [hl] at hc
  exact hc.symm.trans (primeProduct_two e)

private theorem zeroSymbol_head : coordinate 0 (21 : M) = 0 := by
  apply (exponent_existsUnique (2 : M) 21 (by norm_num)).unique
  · simpa only [prime_zero] using coordinate_spec (0 : M) (21 : M)
  · apply (exponentGraph_eval _ _ _).mpr
    refine .inr ⟨by norm_num, 21, by rw [power_zero, one_mul], ?_⟩
    exact fun h => (by decide : ¬(2 : ℕ) ∣ 21) ((dvd_natCast 21 2 (by decide)).mp h)

theorem letter_base_or_gt_subscript {b : ℕ} {t : M} (ht : letter b t) :
    t = (b : M) ∨ 27 < t := by
  obtain ⟨n, _, rfl⟩ := ht
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ n with rfl | ⟨k, rfl⟩
  · exact .inl (Rules.symbolValue_zero _ _)
  · right
    rw [Rules.symbolValue_succ]
    exact (lt_power (2 : M) 27 (by norm_num)).trans_le
      (le_mul_of_one_le_right (power_pos _ _ (by norm_num)).le
        (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp (power_pos (3 : M) _ (by norm_num))))

private theorem functionLetter_gt {t : M} (ht : letter 29 t) : 27 < t := by
  rcases letter_base_or_gt_subscript ht with ht | ht
  · rw [ht]
    norm_num
  · exact ht

theorem numeral_succ_two (k : M) : numeralValue (k + 1) = twoFields 23 (numeralValue k) :=
  numeral_succ k

theorem numeral_head (k : M) : coordinate 0 (numeralValue k) = 0 ∨
    coordinate 0 (numeralValue k) = 23 := by
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ k with rfl | ⟨j, rfl⟩
  · exact .inl (by rw [numeral_zero, zeroSymbol_head])
  · exact .inr (by rw [numeral_succ_two, application_head])

theorem application_ne_numeral (q k : M) : twoFields 29 q ≠ numeralValue k := by
  intro he
  have hh : coordinate 0 (numeralValue k) = 29 := by rw [← he, application_head]
  rcases numeral_head k with h | h <;> rw [hh] at h <;> norm_num at h

theorem substitution_twoFields (x t h q : M) (hx : letter 25 x) (ht : term t)
    (hp : 0 < h) (hsub : h ≠ 27) (hq : 0 < q) :
    substitutionValue x t (twoFields h q) = twoFields h (substitutionValue x t q) := by
  have hnvar : ¬letter 25 (twoFields h q) := by
    intro hv
    rcases variable_head hv with h0 | h27
    · exact hp.ne' ((application_head h q).symm.trans h0)
    · exact hsub ((application_head h q).symm.trans h27)
  have hn : twoFields h q ≠ x := by
    intro he
    apply hnvar
    rwa [he]
  have hnatom : ¬(twoFields h q = 21 ∨ letter 25 (twoFields h q)) := by
    rintro (he | hv)
    · exact hp.ne' ((application_head h q).symm.trans
        ((congrArg (coordinate 0) he).trans zeroSymbol_head))
    · exact hnvar hv
  have hl := application_length hp hq
  have hr := substitutionValue_pos x t q (term_pos ht)
  have hlpos : 0 < length (twoFields h q) := by rw [hl]; norm_num
  have hhpos : 0 < coordinate 0 (twoFields h q) := by rwa [application_head]
  symm
  apply (substitutionValue_iff_fields _ x t (twoFields h q) ht (unaryApplicationNumber_pos _ _)
    hlpos hhpos hn hnatom).mpr
  refine ⟨(application_length hp hr).trans hl.symm, (application_head _ _).trans (application_head _ _).symm, ?_⟩
  intro j hj hj0
  have hj1 := (lt_two_cases (by simpa only [hl] using hj)).resolve_left hj0
  subst j
  simp only [application_argument]

/-- Df7 fixes a numeral under substitution for any variable. -/
theorem substitution_numeral (x t k : M) (hx : letter 25 x) (ht : term t) :
    substitutionValue x t (numeralValue k) = numeralValue k := by
  induction k using ISigma1.sigma1_succ_induction
  · let N : 𝚺₁.Semiformula M 2 := numeralGraph.rew Rew.emb
    let S : 𝚺₁.Semiformula M 4 := substitutionValueGraph.rew Rew.emb
    exact ⟨.mkSigma “k. ∃ n, !N.val n k ∧ !S.val n n &x &t”,
      by intro v; simp [S, N, eq_comm]⟩
  case zero =>
    rw [numeral_zero]
    apply substitutionValue_atom _ _ _ _ (.inl rfl)
    intro he
    rcases letter_base_or_gt_subscript hx with h | h <;> rw [← he] at h <;> norm_num at h
  case succ k ih =>
    rw [numeral_succ_two, substitution_twoFields x t 23 (numeralValue k) hx ht
      (by norm_num) (by norm_num) (numeralValue_pos k), ih]

private theorem substitution_term_cases (x t u : M) (hx : letter 25 x) (ht : term t)
    (hu : term u) :
    u = x ∨ substitutionValue x t u = u ∨
      (∃ q, term q ∧ u = twoFields 23 q ∧
        substitutionValue x t u = twoFields 23 (substitutionValue x t q)) ∨
      27 < coordinate 0 (substitutionValue x t u) := by
  by_cases hux : u = x
  · exact .inl hux
  rcases (term_iff u).mp hu with h0 | hv | ⟨hc, ⟨hl, hh, _, hq⟩ | ⟨hl, hf, _⟩⟩
  · exact .inr (.inl (substitutionValue_atom _ _ _ hux (.inl h0)))
  · exact .inr (.inl (substitutionValue_atom _ _ _ hux (.inr hv)))
  · have he : u = twoFields 23 (coordinate 1 u) := by
      simpa only [hh] using twoFields_of_length_two hl hc
    refine .inr (.inr (.inl ⟨_, hq, he, ?_⟩))
    exact (congrArg (substitutionValue x t) he).trans
      (substitution_twoFields x t 23 _ hx ht (by norm_num) (by norm_num) (term_pos hq))
  · have hh := functionLetter_gt hf
    have hi : compoundInput u := ⟨.inl hu, hl, hc, hh.ne'⟩
    have hs : substitutes (substitutionValue x t u) u t x := ⟨ht, hx, .inl hu, rfl⟩
    have hout := ((substitutes_compound_iff _ _ _ _ ht hx hi).mp hs).2.1
    exact .inr (.inr (.inr (hh.trans_eq hout.symm)))

/-- If replacing a variable by a nonnumeral term produces a numeral, the
original term was that same numeral. -/
theorem numeral_preimage_of_substitution (x a k : M) (hx : letter 25 x) (ha : term a)
    (hn : ∀ n : M, a ≠ numeralValue n) :
    ∀ u : M, term u → substitutionValue x a u = numeralValue k → u = numeralValue k := by
  induction k using ISigma1.pi1_succ_induction
  · let N : 𝚺₁.Semiformula M 2 := numeralGraph.rew Rew.emb
    let T : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
    let S : 𝚺₁.Semiformula M 4 := substitutionValueGraph.rew Rew.emb
    exact ⟨.mkPi “k. ∀ u n, !N.val n k → !T.val u → !S.val n u &x &a → u=n”,
      by intro v; simp [N, T, S, eq_comm]⟩
  case zero =>
    intro u hu hvalue
    rcases substitution_term_cases x a u hx ha hu with h | h | ⟨q, _, _, hh⟩ | h
    · subst u
      exact (hn 0 (by simpa only [substitutionValue_self] using hvalue)).elim
    · exact h.symm.trans hvalue
    · have hd := congrArg (coordinate 0) (hh.symm.trans hvalue)
      rw [application_head, numeral_zero, zeroSymbol_head] at hd
      norm_num at hd
    · rw [hvalue, numeral_zero, zeroSymbol_head] at h
      norm_num at h
  case succ k ih =>
    intro u hu hvalue
    rcases substitution_term_cases x a u hx ha hu with h | h | ⟨q, hq, he, hh⟩ | h
    · subst u
      exact (hn (k + 1) (by simpa only [substitutionValue_self] using hvalue)).elim
    · exact h.symm.trans hvalue
    · have hd := congrArg (coordinate 1) ((hh.symm.trans hvalue).trans (numeral_succ_two k))
      have hq' := ih q hq (by simpa only [application_argument] using hd)
      exact he.trans ((congrArg (twoFields 23) hq').trans (numeral_succ_two k).symm)
    · rw [hvalue, numeral_succ_two, application_head] at h
      norm_num at h

/-- Df10 cannot replace a numerical application on the right of an equation
whose right side is already a numeral. The arguments range over the model. -/
theorem no_numeral_application_context (d k j r b : M) :
    ¬hasContext d (numeralValue k) (twoFields 29 (numeralValue j)) r b := by
  rintro ⟨u, _, hu, ho, hs, _⟩
  have he := numeral_preimage_of_substitution 25 (twoFields 29 (numeralValue j)) k
    ho.1 hs.1 (application_ne_numeral (numeralValue j)) u hu hs.2.2.2.symm
  have hzero : term (21 : M) := (term_iff _).mpr (.inl rfl)
  apply ho.2.2
  rw [he, substitution_numeral 25 21 k ho.1 hzero]

end IdentitySystem
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
