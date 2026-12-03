/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneNumeralInstantiation
public import CategoricalEssentialIncompleteness.V46KleeneDerivedEquationShapePA

/-! # Instantiation of a derived equation in Kleene's equational calculus

Df7 takes a term to a term and an equation to an equation. Df8 detects a
variable by substituting zero. When this substitution leaves the expression
fixed, every numeral substitution for that variable leaves it fixed. Hence
each numeral instance of a derived equation has a deduction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.InstantiatedDeductions
open KleeneEquational.Arithmetic
open NumeralInstantiation

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem substituted_term (x t : M) (ht : term t) (u : M) :
    term u → term (substitutionValue x t u) := by
  induction u using ISigma1.sigma1_order_induction
  · let T : 𝚷₁.Semiformula M 1 := termGraph.pi.rew Rew.emb
    let R : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
    let S : 𝚺₁.Semiformula M 4 := substitutionValueGraph.rew Rew.emb
    refine ⟨.mkSigma “u. !T.val u → ∃ v, !S.val v u &x &t ∧ !R.val v”,?_⟩
    intro v
    have hu : (Semiformula.Eval v Empty.elim) termGraph.pi.val ↔ term (v 0) := by
      simpa only [←Matrix.fun_eq_vec_one v] using term_pi (v 0)
    simp [T,R,S,hu]
  case ind u ih =>
    intro hu
    by_cases hvar : u=x
    · simpa only [hvar,substitutionValue_self] using ht
    by_cases ha : u=21 ∨ letter 25 u
    · simpa only [substitutionValue_atom x t u hvar ha] using hu
    have hc := expression_compound (.inl hu) ha
    have hhpos : 0<coordinate 0 u := pos_iff_ne_zero.mpr (coordinate_ne_zero_of_tuple hc.2.2.1 hc.2.1)
    obtain ⟨canon,hsize,hhead,hargs⟩ := substitutionValue_fields x t u ht (term_pos hu)
      hc.2.1 hhpos hvar ha
    have hpos := substitutionValue_pos x t u (term_pos ht)
    apply (term_iff _).mpr
    refine .inr (.inr ⟨canon,?_⟩)
    rcases (term_iff u).mp hu with h0 | hv | ⟨_,hs | hf⟩
    · exact (ha (.inl h0)).elim
    · exact (ha (.inr hv)).elim
    · obtain ⟨hlen,hh,hsmall,operand⟩ := hs
      have h1 : (1 : M)<length u := by rw [hlen]; norm_num
      refine .inl ⟨hsize.trans hlen,hhead.trans hh,coordinate_lt hpos _,?_⟩
      rw [hargs 1 h1 (by norm_num)]
      exact ih _ hsmall operand
    · obtain ⟨hlen,hh,operands⟩ := hf
      refine .inr ⟨hlen.trans_eq hsize.symm,hhead.symm ▸ hh,?_⟩
      intro i hi
      by_cases h0 : i=0
      · exact .inl h0
      · have hi' := hi.trans_eq hsize
        obtain ⟨hsmall,hterm⟩ := (operands i hi').resolve_left h0
        refine .inr ⟨coordinate_lt hpos _,?_⟩
        rw [hargs i hi' h0]
        exact ih _ hsmall hterm

theorem substituted_equation {c d t x : M} (hd : equationOK d) (hs : substitutes c d t x) :
    equationOK c := by
  have hh : coordinate 0 d=15 := (congrArg (coordinate 0) hd.1.symm).trans (equation_head _ _)
  have hlen := (congrArg length hd.1.symm).trans (equation_length (term_pos hd.2.1) (term_pos hd.2.2))
  have hpos : 0<length d := by rw [hlen]; norm_num
  have hcan : primeProduct d (length d)=d := by
    rw [hlen,primeProduct_three hh]
    exact hd.1
  have hc : compoundInput d := ⟨.inr hd,hpos,hcan,by rw [hh]; norm_num⟩
  have ha := ((substitutes_compound_iff c d t x hs.1 hs.2.1 hc).mp hs).2.2
  refine ⟨substituted_equationNumber hd hs,?_,?_⟩
  · rw [ha 1 (by rw [hlen]; norm_num) (by norm_num)]
    exact substituted_term x t hs.1 _ hd.2.1
  · rw [ha 2 (by rw [hlen]; norm_num) (by norm_num)]
    exact substituted_term x t hs.1 _ hd.2.2

/-- Both inference rules preserve the well-formedness of the conclusion. -/
theorem derived_equation {z p : M} (hp : derives z p) : equationOK (coordinate 0 p) := by
  rcases (derives_iff _ _).mp hp with hi | ⟨hu,_⟩ | ⟨hb,_,_⟩
  · exact isInitial_root_equation hi
  · obtain ⟨hd,_,_,_,_,_,_,hs⟩ := hu.2
    exact substituted_equation hd hs
  · obtain ⟨_,hd,hroot,q,_,hq,_,_,hs⟩ := hb.2
    have hl := (congrArg (coordinate 1) hroot).trans (equation_left _ _)
    have ht := substituted_term 25 _ hs.1 q hq
    refine ⟨derives_equationNumber hp,?_,?_⟩
    · rw [hl]
      exact hd.1.2.1
    · rw [hs.2.2.2]
      exact ht

private theorem variable_ne_zero {x : M} (hx : letter 25 x) : x≠21 := by
  rcases IdentitySystem.letter_base_or_gt_subscript hx with h | h
  · rw [h]
    norm_num
  · intro hh
    rw [hh] at h
    norm_num at h

/-- Substitution of zero detects precisely the expressions fixed by all substitutions
for that variable. The replacement can be any term in the model. -/
theorem substitution_of_fixed_zero (x t : M) (hx : letter 25 x) (ht : term t) (u : M) :
    (term u ∨ equationOK u) → substitutionValue x 21 u=u → substitutionValue x t u=u := by
  induction u using ISigma1.pi1_order_induction
  · let T : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
    let E : 𝚺₁.Semiformula M 1 := equationTest.sigma.rew Rew.emb
    let S : 𝚺₁.Semiformula M 4 := substitutionValueGraph.rew Rew.emb
    refine ⟨.mkPi “u. (!T.val u ∨ !E.val u) → !S.val u u &x 21 →
              ∀ v, !S.val v u &x &t → v=u”,?_⟩
    intro v
    have hT : (Semiformula.Eval v Empty.elim) termGraph.sigma.val ↔ term (v 0) := by
      simpa only [←Matrix.fun_eq_vec_one v] using term_sigma (v 0)
    have hE : (Semiformula.Eval v Empty.elim) equationTest.sigma.val ↔ equationOK (v 0) := by
      simpa only [←Matrix.fun_eq_vec_one v] using equation_sigma (v 0)
    simp [T,E,S,hT,hE,numeral_eq_natCast_app,eq_comm]
  case ind u ih =>
    intro hu hfixed
    by_cases hvar : u=x
    · rw [hvar,substitutionValue_self] at hfixed
      exact ((variable_ne_zero hx) hfixed.symm).elim
    by_cases ha : u=21 ∨ letter 25 u
    · exact substitutionValue_atom x t u hvar ha
    have hc := expression_compound hu ha
    have hz : term (21 : M) := (term_iff _).mpr (.inl rfl)
    have fs : substitutes u u 21 x := ⟨hz,hx,hu,hfixed.symm⟩
    have fixArg := ((substitutes_compound_iff u u 21 x hz hx hc).mp fs).2.2
    have upos : 0<u := (prefix_pos u _).trans_eq hc.2.2.1
    have fs' : substitutes u u t x := (substitutes_compound_iff u u t x ht hx hc).mpr
      ⟨rfl,rfl,fun j hj hj0 => (ih _ (coordinate_lt upos j) (.inl (compound_operand_term hc hj hj0))
        (fixArg j hj hj0).symm).symm⟩
    exact fs'.2.2.2.symm

def instantiateProof (p x n : M) : M := by
  classical
  exact if occurs (coordinate 0 p) x then
    unaryApplicationNumber (substitutionValue x (numeralValue n) (coordinate 0 p)) p else p

/-- A variable absent from the derived equation leaves its proof usable unchanged. -/
theorem instantiateProof_correct {z p x : M} (hp : derives z p) (hx : letter 25 x) (n : M) :
    derives z (instantiateProof p x n) ∧ coordinate 0 (instantiateProof p x n)=
      substitutionValue x (numeralValue n) (coordinate 0 p) := by
  have hd := derived_equation hp
  by_cases ho : occurs (coordinate 0 p) x
  · rw [instantiateProof,ite_eq_left ho]
    exact ⟨derive_instance hp hd ho n,application_head _ _⟩
  · have hfix : substitutionValue x 21 (coordinate 0 p)=coordinate 0 p :=
      Classical.byContradiction fun h => ho ⟨hx,.inr hd,h⟩
    rw [instantiateProof,ite_eq_right ho]
    exact ⟨hp,(substitution_of_fixed_zero x _ hx (GroundSection.numeral_term n) _ (.inr hd) hfix).symm⟩

end Models

def proofFormula (A P : 𝚺₁.Semisentence 3) (O : 𝚫₁.Semisentence 2) (N : 𝚺₁.Semisentence 2)
    (S : 𝚺₁.Semisentence 4) : 𝚺₁.Semisentence 4 := .mkSigma
  “w p x n. ∃ d, !A.val d 0 p ∧ ((¬!O.pi.val d x ∧ w=p) ∨
    (!O.sigma.val d x ∧ ∃ k c a b, !N.val k n ∧ !S.val c d x k ∧
      !P.val a c 2 ∧ !P.val b p 3 ∧ w=a*b))”

def proofGraph := proofFormula componentGraph powerGraph occurrenceTest numeralGraph substitutionValueGraph

theorem proofGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (w p x n : M) :
    proofGraph.val.Evalb ![w,p,x,n] ↔ w=instantiateProof p x n := by
  classical
  by_cases h : occurs (coordinate 0 p) x <;>
    simp [proofGraph,proofFormula,instantiateProof,h,unaryApplicationNumber,numeral_eq_natCast_app]

def instantiationSentence (D : 𝚫₁.Semisentence 2) (V : 𝚫₁.Semisentence 1) (A : 𝚺₁.Semisentence 3)
    (N : 𝚺₁.Semisentence 2) (S P : 𝚺₁.Semisentence 4) : ArithmeticSentence :=
  “(∀ p x n, ∃! w, !P.val w p x n) ∧ ∀ z p x n w d k c, !D.sigma.val p z →
    !V.sigma.val x → !P.val w p x n → !A.val d 0 p → !N.val k n →
    !S.val c d x k → !D.sigma.val w z ∧ !A.val c 0 w”

private theorem instantiationSentence_eval (D : 𝚫₁.Semisentence 2) (V : 𝚫₁.Semisentence 1)
    (A : 𝚺₁.Semisentence 3) (N : 𝚺₁.Semisentence 2) (S P : 𝚺₁.Semisentence 4)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : M↓[ℒₒᵣ] ⊧ instantiationSentence D V A N S P ↔
      (∀ p x n : M, ∃! w, P.val.Evalb ![w,p,x,n]) ∧ ∀ z p x n w d k c : M,
        D.sigma.val.Evalb ![p,z] → V.sigma.val.Evalb ![x] → P.val.Evalb ![w,p,x,n] →
        A.val.Evalb ![d,0,p] → N.val.Evalb ![k,n] → S.val.Evalb ![c,d,x,k] →
        D.sigma.val.Evalb ![w,z] ∧ A.val.Evalb ![c,0,w] := by simp [models_iff,instantiationSentence]

theorem instantiation_PA : 𝗣𝗔 ⊢ instantiationSentence deductionTest (letterDef 25) componentGraph
    numeralGraph substitutionValueGraph proofGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  apply (instantiationSentence_eval _ _ _ _ _ _).mpr
  constructor
  · intro p x n
    simp [proofGraph_eval]
  · intro z p x n w d k c hp hx hw hd hk hc
    rw [proofGraph_eval] at hw
    rw [componentGraph_eval] at hd
    rw [numeralGraph_eval] at hk
    rw [substitutionValueGraph_eval] at hc
    subst w d k c
    have h := instantiateProof_correct ((deduction_sigma p z).mp hp) ((letter_sigma 25 x).mp hx) n
    exact ⟨(deduction_sigma _ _).mpr h.1,(componentGraph_eval _ _ _).mpr h.2.symm⟩

theorem instantiateProof_primrec : Primrec (fun q : ℕ × ℕ × ℕ => instantiateProof q.1 q.2.1 q.2.2) := by
  classical
  let d (q : ℕ × ℕ × ℕ) := component 0 q.1
  let x (q : ℕ × ℕ × ℕ) := q.2.1
  let k (q : ℕ × ℕ × ℕ) := numeral q.2.2
  have hd : Primrec d := component_primrec.comp (Primrec.const 0) Primrec.fst
  have hx : Primrec x := Primrec.fst.comp Primrec.snd
  have hk : Primrec k := (indexedSymbol_primrec zeroSymbol successorSymbol).comp (Primrec.snd.comp Primrec.snd)
  have hs := substitute_primrec.comp ((hx.pair hk).pair hd)
  have h := Primrec.ite (containsVariable_primrec.comp hd hx) (pair_primrec.comp hs Primrec.fst) Primrec.fst
  apply h.of_eq
  intro q
  simp [instantiateProof,occurs_nat,coordinate_nat,substitutionValue_nat,numeralValue_nat,
    unaryApplicationNumber,power_nat,fixedPair_value,d,x,k]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.InstantiatedDeductions
