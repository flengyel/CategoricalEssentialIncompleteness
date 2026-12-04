/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneRightSideReplacement
public import CategoricalEssentialIncompleteness.V46KleeneGroundSectionPA

/-! # The two bounds for numeral instantiation in Df9

An occurrence of a variable lies below the code of its containing equation.
After substitution, the numeral at the same occurrence lies below the new
equation. These inequalities supply the witnesses for Df9 and give a
one-premise Df12 deduction of the instantiated equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.NumeralInstantiation
open KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem equation_head_code {d : M} (hd : equationOK d) : coordinate 0 d=15 :=
  (congrArg (coordinate 0) hd.1.symm).trans (equation_head _ _)

/-- The compound clause of Df7 covers every nonatomic term or equation. -/
theorem expression_compound {u : M} (hu : term u ∨ equationOK u)
    (hatom : ¬(u=23 ∨ letter 25 u)) : compoundInput u := by
  rcases hu with ht | he
  · rcases (term_iff u).mp ht with h0 | hv | ⟨hcanon,hshape⟩
    · exact (hatom (.inl h0)).elim
    · exact (hatom (.inr hv)).elim
    · rcases hshape with ⟨hl,hh,_,_⟩ | ⟨hl,hf,_⟩
      · refine ⟨.inl ht,?_,hcanon,?_⟩
        · rw [hl]
          norm_num
        · rw [hh]
          norm_num
      · refine ⟨.inl ht,hl,hcanon,?_⟩
        rcases IdentitySystem.letter_base_or_gt_subscript hf with h | h
        · rw [h]
          norm_num
        · exact h.ne'
  · have hh := equation_head_code he
    have hl := (congrArg length he.1.symm).trans (equation_length (term_pos he.2.1) (term_pos he.2.2))
    refine ⟨.inr he, ?_, ?_, ?_⟩
    · rw [hl]
      norm_num
    · rw [hl,primeProduct_three hh]
      exact he.1
    · rw [hh]
      norm_num

/-- For an atomic occurrence the expression is the variable itself.
For every proper occurrence, both the variable and its replacement lie
strictly below the expressions containing them. -/
theorem occurrence_bounds (x t : M) (hx : letter 25 x) (ht : term t) (u : M) :
    (term u ∨ equationOK u) → substitutionValue x 23 u≠u →
    (u=x ∧ substitutionValue x t u=t) ∨ (x<u ∧ t<substitutionValue x t u) := by
  induction u using ISigma1.pi1_order_induction
  · let T : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
    let E : 𝚺₁.Semiformula M 1 := equationTest.sigma.rew Rew.emb
    let S : 𝚺₁.Semiformula M 4 := substitutionValueGraph.rew Rew.emb
    refine ⟨.mkPi “u. (!T.val u ∨ !E.val u) → ∀ z, !S.val z u &x 23 →
      z≠u → ∀ v, !S.val v u &x &t → (u=&x ∧ v=&t) ∨ (&x<u ∧ &t<v)”,?_⟩
    intro v
    have ht' : (Semiformula.Eval v Empty.elim) termGraph.sigma.val ↔ term (v 0) := by
      simpa only [← Matrix.fun_eq_vec_one v] using term_sigma (v 0)
    have he' : (Semiformula.Eval v Empty.elim) equationTest.sigma.val ↔ equationOK (v 0) := by
      simpa only [← Matrix.fun_eq_vec_one v] using equation_sigma (v 0)
    simp [T,E,S,ht',he',numeral_eq_natCast_app]
  case ind u ih =>
    intro hu ho
    by_cases hvar : u=x
    · exact .inl ⟨hvar,by rw [hvar,substitutionValue_self]⟩
    by_cases ha : u=23 ∨ letter 25 u
    · exact (ho (substitutionValue_atom x 23 u hvar ha)).elim
    have hc := expression_compound hu ha
    have hz : term (23 : M) := (term_iff _).mpr (.inl rfl)
    have hit : ∃ j<length u, j≠0 ∧ substitutionValue x 23 (coordinate j u)≠coordinate j u := by
      by_contra hn
      apply ho
      have hs : substitutes u u 23 x := (substitutes_compound_iff u u 23 x hz hx hc).mpr
        ⟨rfl,rfl,fun j hj h0 => Eq.symm (Classical.byContradiction fun hh => hn ⟨j,hj,h0,hh⟩)⟩
      exact hs.2.2.2.symm
    obtain ⟨j,hj,hj0,hchange⟩ := hit
    have operand := compound_operand_term hc hj hj0
    have upos : 0<u := (prefix_pos u _).trans_eq hc.2.2.1
    have smaller := coordinate_lt upos j
    have hsub : substitutes (substitutionValue x t u) u t x := ⟨ht,hx,hu,rfl⟩
    have hcoord := ((substitutes_compound_iff _ _ _ _ ht hx hc).mp hsub).2.2 j hj hj0
    have after : substitutionValue x t (coordinate j u) < substitutionValue x t u := by
      rw [←hcoord]
      exact coordinate_lt (substitutionValue_pos _ _ _ (term_pos ht)) _
    rcases ih _ smaller (.inl operand) hchange with ⟨hv,hs⟩ | ⟨hv,hs⟩
    · exact .inr ⟨lt_of_eq_of_lt hv.symm smaller,lt_of_eq_of_lt hs.symm after⟩
    · exact .inr ⟨hv.trans smaller,hs.trans after⟩

theorem equation_occurrence_bounds {x t d : M} (hd : equationOK d) (ho : occurs d x)
    (ht : term t) : x<d ∧ t<substitutionValue x t d := by
  rcases occurrence_bounds x t ho.1 ht d (.inr hd) ho.2.2 with ⟨hvar,_⟩ | h
  · have hv : letter 25 d := hvar.symm ▸ ho.1
    rcases variable_head hv with hh | hh <;> rw [equation_head_code hd] at hh <;> norm_num at hh
  · exact h

/-- The exact Df9 test with the bounds supplied by the occurrence. -/
theorem unaryStep_iff (c d : M) : unaryStep c d ↔
    equationOK d ∧ ∃ x n : M, occurs d x ∧ numeralCode n ∧ substitutes c d n x := by
  constructor
  · rintro ⟨hd,x,_,n,_,ho,hn,hs⟩
    exact ⟨hd,x,n,ho,hn,hs⟩
  · rintro ⟨hd,x,n,ho,hn,hs⟩
    obtain ⟨hx,ht⟩ := equation_occurrence_bounds hd ho hs.1
    rw [← hs.2.2.2] at ht
    exact ⟨hd,x,hx,n,ht,ho,hn,hs⟩

theorem instantiate {d x : M} (hd : equationOK d) (ho : occurs d x) (n : M) :
    unaryStep (substitutionValue x (numeralValue n) d) d := by
  apply (unaryStep_iff _ _).mpr
  exact ⟨hd,x,numeralValue n,ho,⟨n,FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr (numeral_lower n),rfl⟩,
    GroundSection.numeral_term n,ho.1,.inr hd,rfl⟩

theorem derive_unary {z p c : M} (hp : derives z p) (hc : unaryStep c (coordinate 0 p)) :
    derives z (unaryApplicationNumber c p) := by
  apply (derives_iff _ _).mpr
  right
  left
  rw [application_argument]
  refine ⟨?_,hp⟩
  unfold unaryNode
  rw [application_head]
  exact ⟨rfl,hc⟩

theorem derive_instance {z p x : M} (hp : derives z p) (hd : equationOK (coordinate 0 p))
    (ho : occurs (coordinate 0 p) x) (n : M) :
    derives z (unaryApplicationNumber (substitutionValue x (numeralValue n) (coordinate 0 p)) p) :=
  derive_unary hp (instantiate hd ho n)

end Models

def boundsSentence (E T : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2)
    (S : 𝚺₁.Semisentence 4) : ArithmeticSentence :=
  “∀ d x t v, !E.sigma.val d → !O.sigma.val d x → !T.sigma.val t →
    !S.val v d x t → x<d ∧ t<v”

private theorem boundsSentence_eval (E T : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2)
    (S : 𝚺₁.Semisentence 4) {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    M↓[ℒₒᵣ] ⊧ boundsSentence E T O S ↔ ∀ d x t v : M,
      E.sigma.val.Evalb ![d] → O.sigma.val.Evalb ![d,x] → T.sigma.val.Evalb ![t] →
      S.val.Evalb ![v,d,x,t] → x<d ∧ t<v := by simp [models_iff,boundsSentence]

theorem bounds_PA : 𝗣𝗔 ⊢ boundsSentence equationTest termGraph occurrenceTest substitutionValueGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  apply (boundsSentence_eval _ _ _ _).mpr
  intro d x t v hd ho ht hs
  rw [substitutionValueGraph_eval] at hs
  rw [hs]
  exact equation_occurrence_bounds ((equation_sigma d).mp hd) ((occurrence_sigma d x).mp ho)
    ((term_sigma t).mp ht)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.NumeralInstantiation
