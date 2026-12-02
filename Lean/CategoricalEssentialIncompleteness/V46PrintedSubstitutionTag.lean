/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxWordComparison
public import CategoricalEssentialIncompleteness.V46ConcreteNamedSubstitutionAlgorithmTyped
public import CategoricalEssentialIncompleteness.V46NamedPostfixEncoding
public import Mathlib.Computability.Primrec.List

/-! # The numerical substitution tag of Proposition 6.7 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical

namespace CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag

open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.NatVectors
open SyntaxLabelRecords SyntaxLabelRecords.Constructor ConcreteNamedSubstitution

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Test the tag and the full record length, accepting every possible numerical label. -/
def recordTest {d : ℕ} : List (Constructor d) → M → Prop
  | [],_ => False
  | c :: cs,r => r = c.record (ExponentialLists.entry r 1) ∨ recordTest cs r

theorem recordTest_iff {d : ℕ} (cs : List (Constructor d)) (r : M) :
    recordTest cs r ↔ ∃ c ∈ cs, ∃ l : M, r = c.record l := by
  induction cs with
  | nil => simp [recordTest]
  | cons c cs ih =>
    rw [recordTest,ih]
    constructor
    · rintro (h | ⟨e,he,w,hw⟩)
      · exact ⟨c,List.mem_cons_self,_,h⟩
      · exact ⟨e,List.mem_cons_of_mem _ he,w,hw⟩
    · rintro ⟨e,he,w,rfl⟩
      rcases List.mem_cons.mp he with rfl | he
      · left
        by_cases h : e.labelled = true
        · rw [label_record e w h]
        · simp [Constructor.record,h]
      · exact Or.inr ⟨e,he,w,rfl⟩

theorem recordTest_primrec {d : ℕ} (cs : List (Constructor d)) :
    PrimrecPred (recordTest (M := ℕ) cs) := by
  induction cs with
  | nil => exact ⟨fun _ => isFalse id,Primrec.const false⟩
  | cons c cs h =>
    have hc : Primrec (fun r : ℕ => c.record (ExponentialLists.entry r 1)) := by
      apply (printed c (.label .input)).eval_primrec.of_eq
      intro r
      simp only [printed_eval,RecordExpression.eval]
    exact (Primrec.eq.comp Primrec.id hc).or h

variable (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ)

/-- Parse syntax and the arities of its records without testing membership of any symbol predicate. -/
def Parses (s : Bool) (z : M) : Prop :=
  (∀ i < ExponentialLists.length z, recordTest (all d) (ExponentialLists.entry z i)) ∧
    let w := toPolynomialWord d z
    Postfix.run (termShape V σ d) (formulaShape V π d) w 1 = adjoin (Arithmetic.pair w (if s then 1 else 0)) 0 + 1

theorem parses_of_member (s : Bool) (z : M) (hz : (printedCarrier d V σ π s).val.Evalb ![z]) :
    Parses V σ π d s z := by
  obtain ⟨hs,hw⟩ := (printedCarrier_eval d V σ π s z).mp hz
  refine ⟨?_,((Postfix.carrier_eval s _ _ _).mp hw).2⟩
  intro i hi
  obtain ⟨c,l,hr,_⟩ := (printedCoefficients_iff V σ π d z).mp hs i hi
  exact (recordTest_iff _ _).mpr ⟨c,mem_all c,l,hr⟩

theorem parses_primrec (s : Bool) : PrimrecPred (Parses (M := ℕ) V σ π d s) := by
  have body : PrimrecRel (fun i z : ℕ => recordTest (all d) (ExponentialLists.entry z i)) :=
    (recordTest_primrec (all d)).comp ((nth_primrec.comp (ExponentialLists.decode_primrec.comp Primrec.snd) Primrec.fst))
  have rows : PrimrecPred (fun z : ℕ => ∀ i < ExponentialLists.length z, recordTest (all d) (ExponentialLists.entry z i)) :=
    body.forall_lt.comp (len_primrec.comp ExponentialLists.decode_primrec) Primrec.id
  have w := toWord_primrec d
  have parseRun : Primrec (fun z : ℕ => Postfix.run (termShape V σ d) (formulaShape V π d) (toPolynomialWord d z) 1) := (run_primrec (termShape V σ d) (formulaShape V π d)).comp w (Primrec.const 1)
  have finalStack : Primrec (fun z : ℕ => adjoin (Arithmetic.pair (toPolynomialWord d z) (if s then 1 else 0)) 0 + 1) :=
    Primrec.succ.comp (adjoin_primrec.comp (pair_primrec.comp w (Primrec.const (if s then 1 else 0))) (Primrec.const 0))
  exact rows.and (Primrec.eq.comp parseRun finalStack)

/-- The result code uses its success bit only after both raw inputs pass their sort tests. -/
def tag (x replacement word : M) : M :=
  if Parses V σ π d false replacement ∧ Parses V σ π d true word then
    substitutionFreeFor V σ π d x (toPolynomialWord d replacement) (toPolynomialWord d word)
  else 0

private theorem choose_tag_primrec (P Q : ℕ → Prop) (f : ℕ → ℕ → ℕ → ℕ) (v : ℕ → ℕ)
    (hp : PrimrecPred P) (hq : PrimrecPred Q) (hv : Primrec v) (hf : Primrec (fun p : ℕ × ℕ × ℕ => f p.1 p.2.1 p.2.2)) :
    Primrec (fun p : ℕ × ℕ × ℕ => if P p.2.1 ∧ Q p.2.2 then f p.1 (v p.2.1) (v p.2.2) else 0) := by
  have t : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have b : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have domain : PrimrecPred (fun p : ℕ × ℕ × ℕ => P p.2.1 ∧ Q p.2.2) := (hp.comp t).and (hq.comp b)
  have args : Primrec (fun p : ℕ × ℕ × ℕ => (p.1,v p.2.1,v p.2.2)) :=
    Primrec.pair Primrec.fst (Primrec.pair (hv.comp t) (hv.comp b))
  exact Primrec.ite domain (hf.comp args) (Primrec.const 0)

theorem tag_primrec : Primrec (fun p : ℕ × ℕ × ℕ => tag V σ π d p.1 p.2.1 p.2.2) := by
  apply (choose_tag_primrec (Parses V σ π d false) (Parses V σ π d true)
    (substitutionFreeFor V σ π d) (toPolynomialWord d) (parses_primrec V σ π d false)
    (parses_primrec V σ π d true) (toWord_primrec d) (substitutionFreeFor_primrec V σ π d)).of_eq
  intro p
  by_cases h : Parses V σ π d false p.2.1 ∧ Parses V σ π d true p.2.2 <;> simp [tag,h]

theorem tag_on_carriers (x t φ : M) (ht : (printedCarrier d V σ π false).val.Evalb ![t])
    (hφ : (printedCarrier d V σ π true).val.Evalb ![φ]) :
    tag V σ π d x t φ = substitutionFreeFor V σ π d x (toPolynomialWord d t) (toPolynomialWord d φ) := by
  have h : Parses V σ π d false t ∧ Parses V σ π d true φ :=
    ⟨parses_of_member V σ π d false t ht,parses_of_member V σ π d true φ hφ⟩
  exact ite_eq_left h

theorem tag_on_ill_formed_input (x t φ : M)
    (h : ¬ Parses V σ π d false t ∨ ¬ Parses V σ π d true φ) : tag V σ π d x t φ = 0 := by
  rcases h with h | h <;> simp [tag,h]

theorem empty_is_malformed (s : Bool) : ¬ Parses V σ π d s (0 : M) := by
  intro h
  have hh := h.2
  simp [toPolynomialWord] at hh

theorem tag_one_iff_success_on_carriers (x t φ : M)
    (ht : (printedCarrier d V σ π false).val.Evalb ![t])
    (hφ : (printedCarrier d V σ π true).val.Evalb ![φ]) :
    tag V σ π d x t φ = 1 ↔
      π₂ (substitutionResult V σ π d x (toPolynomialWord d t) (toPolynomialWord d φ)) = 1 := by
  rw [tag_on_carriers V σ π d x t φ ht hφ]
  exact substitutionFreeFor_iff_success V σ π d _ _ _
    ((printedCarrier_eval d V σ π false t).mp ht).2 ((printedCarrier_eval d V σ π true φ).mp hφ).2

/-- Binding the substitution variable can hide a malformed replacement in the unguarded computation. -/
theorem equal_binder_with_empty_replacement (x body : M) (hx : V.val.Evalb ![x])
    (hb : (nativeCarrier d V σ π true).val.Evalb ![body]) :
    substitutionFreeFor V σ π d x 0
        (constructor true (formulaShape V π d) ⟪⟪x,body⟫,1⟫) = 1 ∧
      tag V σ π d x 0 (fromPolynomialWord d (constructor true (formulaShape V π d) ⟪⟪x,body⟫,1⟫)) = 0 := by
  exact ⟨substitutionFreeFor_equal_binder V σ π d x 0 body hx hb,
    tag_on_ill_formed_input V σ π d x 0 _ (Or.inl (empty_is_malformed V σ π d false))⟩

/-- On the genuine formula ∀x (x=x), the existing raw algorithm succeeds with the empty
replacement and the printed tag is zero. The signature bound is zero. -/
theorem empty_replacement_counterexample :
    let A := NamedPostfixEncoding.variableCarrier
    let symbols := fun _ : ℕ => A
    let φ : NamedFiniteSyntax.Formula (NamedPostfixEncoding.Symbols symbols)
        (NamedPostfixEncoding.Symbols symbols) 0 := .equal (.var 0) (.var 0)
    let b := NamedPostfixEncoding.formulaCode φ
    let f := constructor true (formulaShape A symbols 0) ⟪⟪(0 : ℕ),b⟫,1⟫
    π₂ (substitutionResult A symbols symbols 0 0 0 f) = 1 ∧
      substitutionFreeFor A symbols symbols 0 0 0 f = 1 ∧
      tag A symbols symbols 0 0 0 (fromPolynomialWord 0 f) = 0 := by
  let A := NamedPostfixEncoding.variableCarrier
  let s := fun _ : ℕ => A
  let φ : NamedFiniteSyntax.Formula (NamedPostfixEncoding.Symbols s)
      (NamedPostfixEncoding.Symbols s) 0 := .equal (.var 0) (.var 0)
  let b := NamedPostfixEncoding.formulaCode φ
  have hv : A.val.Evalb ![(0 : ℕ)] := by simp [A,NamedPostfixEncoding.variableCarrier]
  have hb : (nativeCarrier 0 A s s true).val.Evalb ![b] := NamedPostfixEncoding.formulaCode_member φ
  refine ⟨?_,equal_binder_with_empty_replacement A s s 0 0 b hv hb⟩
  change π₂ (substitutionResult A s s 0 0 0 (constructor true (formulaShape A s 0) ⟪⟪(0 : ℕ),b⟫,1⟫)) = 1
  rw [substitutionResult_equal_binder A s s 0 0 0 b hv hb]
  simp [ok]

end CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag
