/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointFormulas

/-! # Admissible substitution in endpoint formulas

The categorical substitution morphism for the nullary signature of Proposition 10.8
agrees on represented formulas with substitution in their finite trees.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.EndpointSyntax

universe v u
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {W V X : D}
variable (S : CategoricalSyntax V (fun _ => ⊥_ D) (fun _ => X) 0)

def pairF (p : W ⟶ S.substitutionParameters) (f : W ⟶ S.algebra.a.2) :
    W ⟶ S.substitutionCarriers.2 :=
  prod.lift p f ≫ S.substitutionFold.2.left ≫ prod.snd
def pairT (p : W ⟶ S.substitutionParameters) (f : W ⟶ S.algebra.a.1) :
    W ⟶ S.substitutionCarriers.1 :=
  prod.lift p f ≫ S.substitutionFold.1.left ≫ prod.snd

@[simp, reassoc (attr := simp)] theorem pairF_fst (p : W ⟶ S.substitutionParameters)
    (f : W ⟶ S.algebra.a.2) :
    pairF S p f ≫ prod.fst = f := by simpa [pairF] using S.formula_fold_original_value p f

theorem pairF_snd (p : W ⟶ S.substitutionParameters) (f : W ⟶ S.algebra.a.2) :
    pairF S p f ≫ prod.snd = prod.lift f p ≫ S.formulaSubstitutionOption := by
  simp [pairF, CategoricalSyntax.formulaSubstitutionOption, prod.braiding_hom,
    prod.comp_lift_assoc]

theorem pairT_snd (p : W ⟶ S.substitutionParameters) (f : W ⟶ S.algebra.a.1) :
    pairT S p f ≫ prod.snd = prod.lift f p ≫ S.termSubstitution := by
  simp [pairT, CategoricalSyntax.termSubstitution, prod.braiding_hom, prod.comp_lift_assoc]

theorem eq_step (p : W ⟶ S.substitutionParameters) (a b : W ⟶ S.algebra.a.1) :
    pairF S p (prod.lift a b ≫ S.equalityConstructor) ≫ prod.snd =
      prod.lift (pairT S p a ≫ prod.snd) (pairT S p b ≫ prod.snd) ≫
        S.equalityConstructor ≫ coprod.inr := by
  change (prod.lift p _ ≫ S.substitutionFold.2.left ≫ prod.snd) ≫ _ = _
  rw [S.equality_fold_value p a b]
  simp [CategoricalSyntax.equalitySubstitutionPair, SyntaxPolynomial.power,
    SyntaxPolynomial.eval, SyntaxPolynomial.productFunctor, CategoricalSyntax.termResultProjection,
    prod.lift_map_assoc, pairT]

theorem neg_step (p : W ⟶ S.substitutionParameters) (f : W ⟶ S.algebra.a.2) :
    pairF S p (f ≫ S.negationConstructor) ≫ prod.snd =
      (pairF S p f ≫ prod.snd) ≫ OptionSyntax.map S.negationConstructor := by
  change (prod.lift p _ ≫ S.substitutionFold.2.left ≫ prod.snd) ≫ _ = _
  rw [S.negation_fold_value p f]
  simp [CategoricalSyntax.negationSubstitutionPair, pairF]

theorem imp_step (p : W ⟶ S.substitutionParameters) (a b : W ⟶ S.algebra.a.2) :
    pairF S p (prod.lift a b ≫ S.implicationConstructor) ≫ prod.snd =
      prod.lift (pairF S p a ≫ prod.snd) (pairF S p b ≫ prod.snd) ≫
        OptionSyntax.binary S.implicationConstructor := by
  change (prod.lift p _ ≫ S.substitutionFold.2.left ≫ prod.snd) ≫ _ = _
  rw [S.implication_fold_value p a b]
  simp [CategoricalSyntax.implicationSubstitutionPair, prod.lift_map_assoc, pairF]

variable (n : ℕ → (W ⟶ V))
variable (hname : ∀ x y, prod.lift (n x) (n y) ≫ S.decidableVariables.test =
  Two.constant W (x == y))
def param (x t : ℕ) : W ⟶ S.substitutionParameters := prod.lift (n x) (Tm S n t)

include hname in
theorem variable_step (x t y : ℕ) :
    pairT S (param S n x t) (Tm S n y) ≫ prod.snd = Tm S n (Tree.replace x t y) := by
  rw [pairT_snd, Tm, S.variable_substitution]
  simp only [param, prod.lift_fst, prod.lift_snd, hname]
  have h := Two.comp_branch (Two.constant W (y == x)) (n y ≫ S.variableConstructor)
    (Tm S n t) (𝟙 W) (y == x) (Category.id_comp _)
  by_cases eq : y = x <;> simpa [Tree.replace, Tm, eq] using h

def option (o : Option (Tree (W ⟶ X))) : W ⟶ OptionSyntax.obj S.algebra.a.2 :=
  match o with
  | some f => encode S n f ≫ coprod.inr
  | none => OptionSyntax.fail

include hname in
theorem all_step (x t y : ℕ) (a : Tree (W ⟶ X)) :
    let p := param S n x t
    let z := pairF S p (encode S n a)
    pairF S p (prod.lift (n y) (encode S n a) ≫ S.quantifierConstructor) ≫ prod.snd =
      if y = x then encode S n (.all y a) ≫ coprod.inr
      else if !a.free x || !(y == t) then
        prod.lift (n y) (z ≫ prod.snd) ≫ OptionSyntax.coefficient S.quantifierConstructor
      else OptionSyntax.fail := by
  intro p z
  let k := prod.lift p (prod.lift (n y) z)
  have he : k ≫ S.quantifierEquality = Two.constant W (y == x) := by
    simp [k, CategoricalSyntax.quantifierEquality, p, param, prod.comp_lift_assoc, hname]
  have hc : k ≫ S.captureAllowed = Two.constant W (!a.free x || !(y == t)) := by
    simp [k, CategoricalSyntax.captureAllowed, p, param, Two.comp_binary, Two.comp_unary,
      prod.comp_lift_assoc, z, pairF_fst, Tm, S.variable_membership, hname, occurs S n hname]
  have ho : k ≫ S.quantifierOriginal = encode S n (.all y a) := by
    simp [k, CategoricalSyntax.quantifierOriginal, z, encode, prod.comp_lift_assoc]
  change (prod.lift p _ ≫ S.substitutionFold.2.left ≫ prod.snd) ≫ _ = _
  rw [S.quantifier_fold_value]
  change (k ≫ S.quantifierSubstitutionPair) ≫ _ = _
  rw [Category.assoc, CategoricalSyntax.quantifierSubstitutionPair, prod.lift_snd]
  by_cases hy : y = x
  · simp only [hy, beq_self_eq_true] at he
    simp only [hy, ↓reduceIte]
    unfold CategoricalSyntax.quantifierSubstitutionResult
    rw [Two.comp_branch _ _ _ k true (by simpa [hy] using he)]
    simpa [Category.assoc, hy] using congrArg (fun q => q ≫ coprod.inr) ho
  · have hn : k ≫ S.quantifierEquality = Two.constant W false := by
      rw [he, beq_eq_false_iff_ne.mpr hy]
    simp only [hy, ↓reduceIte]
    cases hb : (!a.free x || !(y == t)) with
    | false => exact S.quantifierSubstitution_distinct_capture k hn (hc.trans (by rw [hb]))
    | true =>
      rw [S.quantifierSubstitution_distinct_allowed k hn (hc.trans (by rw [hb]))]
      simp [k, prod.comp_lift_assoc]

include hname in
theorem substitution (x t : ℕ) (f : Tree (W ⟶ X)) :
    prod.lift (encode S n f) (param S n x t) ≫ S.formulaSubstitutionOption =
      option S n (f.subst x t) := by
  rw [← pairF_snd]
  induction f with
  | equal a b =>
    simp only [encode, eq_step, variable_step S n hname, Tree.subst, option, Category.assoc]
  | atom a =>
    have hc : (a ≫ NullaryInterpretation.atomFormula S) ≫ S.formulaOccurrences =
        terminal.from W ≫ S.lists.algebra.nil := by
      simp [NullaryInterpretation.atom_occurrences]
    change (prod.lift _ _ ≫ S.substitutionFold.2.left ≫ prod.snd) ≫ _ = _
    simp only [encode]
    rw [S.closed_formula_fold_value _ _ hc]
    simp [Tree.subst, encode, option]
  | neg a ih =>
    rw [encode, neg_step, ih]
    cases ha : a.subst x t <;> simp [Tree.subst, option, ha, encode]
  | imp a b ih jh =>
    rw [encode, imp_step, ih, jh]
    cases ha : a.subst x t <;> cases hb : b.subst x t <;>
      simp [Tree.subst, ha, hb, option, encode, OptionSyntax.binary_fail_left,
        OptionSyntax.binary_ok_fail, OptionSyntax.binary_ok]
  | all y a ih =>
    rw [encode, all_step S n hname]
    by_cases he : y = x
    · simp [Tree.subst, he, option]
    · cases hc : (!a.free x || !(y == t)) <;> cases ha : a.subst x t <;>
        simp [Tree.subst, he, hc, ha, ih, option, encode, OptionSyntax.coefficient_fail,
          OptionSyntax.coefficient_ok]

end CategoricalEssentialIncompleteness.V46.EndpointSyntax
