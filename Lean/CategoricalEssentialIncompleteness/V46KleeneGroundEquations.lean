/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneFiniteInstancesPA
public import CategoricalEssentialIncompleteness.V46KleeneInstantiatedDeductions

/-! # Ground equations in the native equational calculus

An equation is derivable from a system if a Df12 deduction from that system
has the stated two sides. Closed terms are fixed by substitution. On a
closed right side, a numerical equation for the entire expression yields
the equation with its resulting numeral.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundEquations
open KleeneEquational.Arithmetic InstantiatedDeductions RightSideReplacement FunctionTerms
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

abbrev Derivable (z l r : M) : Prop := provesNumber z (equationNumber l r)

def ClosedTerm (u : M) : Prop := term u ∧ ∀ x t : M, letter 25 x → term t → substitutionValue x t u=u

theorem closed_numeral (n : M) : ClosedTerm (numeralValue n) :=
  ⟨GroundSection.numeral_term n,fun x t hx ht => IdentitySystem.substitution_numeral x t n hx ht⟩

theorem equation_closed {l r : M} (hl : ClosedTerm l) (hr : ClosedTerm r) : closedEq (equationNumber l r) := by
  refine ⟨equation_ok hl.1 hr.1,?_⟩
  intro x _ ho
  have hz : term (23 : M) := (term_iff _).mpr (.inl rfl)
  apply ho.2.2
  rw [substitution_equation x 23 l r ho.1 hz hl.1 hr.1,hl.2 x 23 ho.1 hz,hr.2 x 23 ho.1 hz]

/-- In Df10 the context marked with the first variable is strictly smaller
than the old right side of the closed equation. -/
theorem context_lt_right {d e u : M} (hd : closedEq d) (he : numericalEq e)
    (hu : term u) (marked : occurs u 25)
    (plug : substitutionValue 25 (coordinate 1 e) u = coordinate 2 d) :
    u < coordinate 2 d := by
  have le := term_le_substitution 25 (coordinate 1 e) he.1.2.1
    (application_gt_variable he.2.1 he.1.2.1).le u hu
  rw [plug] at le
  apply lt_of_le_of_ne le
  intro eq
  rw [eq] at marked
  have zeroTerm : term (23 : M) := (term_iff _).mpr (.inl rfl)
  have inEquation : occurs d 25 := by
    refine ⟨marked.1, .inr hd.1, ?_⟩
    intro fixed
    have both := substitution_equation 25 23 (coordinate 1 d) (coordinate 2 d)
      marked.1 zeroTerm hd.1.2.1 hd.1.2.2
    rw [hd.1.1, fixed] at both
    exact marked.2.2 (by simpa only [equation_right] using congrArg (coordinate 2) both.symm)
  exact hd.2 25 (NumeralInstantiation.equation_occurrence_bounds hd.1 inEquation zeroTerm).1 inEquation

theorem binaryStep_iff_marked_right (c d e : M) : binaryStep c d e ↔
    numericalEq e ∧ closedEq d ∧ c = equationNumber (coordinate 1 d) (coordinate 2 c) ∧
      ∃ u < coordinate 2 d, term u ∧ occurs u 25 ∧
        substitutionValue 25 (coordinate 1 e) u = coordinate 2 d ∧
        substitutionValue 25 (coordinate 2 e) u = coordinate 2 c := by
  rw [binaryStep_iff]
  constructor
  · rintro ⟨he, hd, hc, u, hu, hm, old, new⟩
    exact ⟨he, hd, hc, u, context_lt_right hd he hu hm old, hu, hm, old, new⟩
  · rintro ⟨he, hd, hc, u, _, hu, hm, old, new⟩
    exact ⟨he, hd, hc, u, hu, hm, old, new⟩

theorem substitute {z l r x : M} (h : Derivable z l r) (hx : letter 25 x) (n : M) :
    Derivable z (substitutionValue x (numeralValue n) l) (substitutionValue x (numeralValue n) r) := by
  obtain ⟨p,hp,he⟩ := h
  have hd := derived_equation hp
  rw [he] at hd
  have hl : term l := by simpa only [equation_left] using hd.2.1
  have hr : term r := by simpa only [equation_right] using hd.2.2
  obtain ⟨hinst,hroot⟩ := instantiateProof_correct hp hx n
  exact ⟨_,hinst,hroot.trans ((congrArg (substitutionValue x (numeralValue n)) he).trans
    (substitution_equation x _ l r hx (GroundSection.numeral_term n) hl hr))⟩

theorem numerical_equation {l : M} (hl : term l) (hn : numericalApp l) (y : M) :
    numericalEq (equationNumber l (numeralValue y)) := by
  refine ⟨equation_ok hl (GroundSection.numeral_term y),?_,?_⟩
  · simpa only [equation_left] using hn
  · rw [equation_right]
    exact ⟨y,FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr (numeral_lower y),rfl⟩

theorem binary_conclusion (c p q : M) : coordinate 0 (deductionNumber c p q)=c := by
  have h5 := coordinate_prime_power (0:M) (2:M) q
  rw [primeAt_two] at h5
  have hcode : deductionNumber c p q=unaryApplicationNumber c p*power 5 q := by
    rw [deductionNumber,unaryApplicationNumber,mul_assoc]
  rw [hcode,coordinate_mul 0 (unaryApplicationNumber_pos c p) (power_pos 5 q (by norm_num)),
    application_head,h5]
  norm_num

theorem replace {z l q call b : M} (h : Derivable z l q) (k : Derivable z call b)
    (hq : closedEq (equationNumber l q)) (hk : numericalEq (equationNumber call b))
    {u a : M} (hu : term u) (ho : occurs u 25)
    (hfirst : substitutionValue 25 call u=q) (hsecond : substitutionValue 25 b u=a) :
    Derivable z l a := by
  obtain ⟨p,hp,hpr⟩ := h
  obtain ⟨s,hs,hsr⟩ := k
  have hc : binaryStep (equationNumber l a) (coordinate 0 p) (coordinate 0 s) := by
    rw [hpr,hsr,binaryStep_iff]
    simp only [equation_left,equation_right]
    exact ⟨hk,hq,True.intro,u,hu,ho,hfirst,hsecond⟩
  exact ⟨_,derive_binary hp hs hc,binary_conclusion _ _ _⟩

theorem replace_call {z l call : M} (h : Derivable z l call) (k : M)
    (hcall : Derivable z call (numeralValue k)) (hl : ClosedTerm l)
    (hc : ClosedTerm call) (hn : numericalApp call) : Derivable z l (numeralValue k) := by
  have hv : letter 25 (25 : M) :=
    ⟨0,FFL.FirstOrder.Arithmetic.zero_le _,(Rules.symbolValue_zero _ _).symm⟩
  have hu : term (25 : M) := (term_iff _).mpr (.inr (.inl hv))
  have ho : occurs (25 : M) 25 := ⟨hv,.inl hu,by rw [substitutionValue_self]; norm_num⟩
  exact replace h hcall (equation_closed hl hc) (numerical_equation hc.1 hn _) hu ho
    (substitutionValue_self _ _) (substitutionValue_self _ _)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundEquations
