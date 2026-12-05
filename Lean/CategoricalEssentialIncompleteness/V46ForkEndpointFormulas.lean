/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CategoricalSubstitutionValues
public import CategoricalEssentialIncompleteness.V46CategoricalVariableSubstitution
public import CategoricalEssentialIncompleteness.V46NullarySyntaxInterpretation
public import CategoricalEssentialIncompleteness.V46OptionSyntaxNaturality

/-! # Formulas of the two-element endpoint model

A formula in the nullary signature of Proposition 10.8 is built from variable equalities
and labeled atoms. Its interpretation uses Boolean assignments to the variables.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.EndpointSyntax

inductive Tree (Atom : Type*) where
  | equal (x y : ℕ)
  | atom (a : Atom)
  | neg (φ : Tree Atom)
  | imp (φ ψ : Tree Atom)
  | all (x : ℕ) (φ : Tree Atom)

namespace Tree
variable {Atom : Type*}

def free (x : ℕ) : Tree Atom → Bool
  | .equal a b => (x == a) || (x == b)
  | .atom _ => false
  | .neg a => a.free x
  | .imp a b => a.free x || b.free x
  | .all y a => !(x == y) && a.free x

def replace (x t y : ℕ) : ℕ := if y = x then t else y

def subst (x t : ℕ) : Tree Atom → Option (Tree Atom)
  | .equal a b => some (.equal (replace x t a) (replace x t b))
  | .atom a => some (.atom a)
  | .neg a => (a.subst x t).map .neg
  | .imp a b => return .imp (← a.subst x t) (← b.subst x t)
  | .all y a => if y = x then some (.all y a)
    else if !a.free x || !(y == t) then (a.subst x t).map (.all y)
    else none

def Holds (atoms : Atom → Prop) : Tree Atom → (ℕ → Bool) → Prop
  | .equal x y, ρ => ρ x = ρ y
  | .atom a, _ => atoms a
  | .neg a, ρ => ¬a.Holds atoms ρ
  | .imp a b, ρ => a.Holds atoms ρ → b.Holds atoms ρ
  | .all y a, ρ => ∀ z, a.Holds atoms (Function.update ρ y z)

theorem congr_holds (φ : Tree Atom) (atoms : Atom → Prop) {ρ τ : ℕ → Bool}
    (h : ∀ x, φ.free x = true → ρ x = τ x) :
    φ.Holds atoms ρ ↔ φ.Holds atoms τ := by
  induction φ generalizing ρ τ with
  | equal x y => simp only [Holds, h x (by simp [free]), h y (by simp [free])]
  | atom _ => rfl
  | neg φ ih => exact not_congr (ih h)
  | imp φ ψ ih jh =>
    exact imp_congr (ih (fun x hx => h x (by simp [free, hx])))
      (jh (fun x hx => h x (by simp [free, hx])))
  | all y φ ih =>
    apply forall_congr'
    intro a
    apply ih
    intro x hx
    by_cases he : x = y
    · simp [he]
    · simpa [he] using h x (by simp [free, he, hx])

theorem holds_subst (φ ψ : Tree Atom) (x t : ℕ) (atoms : Atom → Prop)
    (ρ : ℕ → Bool) (h : φ.subst x t = some ψ) :
    ψ.Holds atoms ρ ↔ φ.Holds atoms (Function.update ρ x (ρ t)) := by
  induction φ generalizing ψ ρ with
  | equal a b =>
    simp only [subst, Option.some.injEq] at h
    subst ψ
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [Holds, replace, ha, hb]
  | atom a =>
    simp only [subst, Option.some.injEq] at h
    subst ψ
    rfl
  | neg a ih =>
    cases ha : a.subst x t with
    | none => simp [subst, ha] at h
    | some b =>
      simp only [subst, ha, Option.map_some, Option.some.injEq] at h
      subst ψ
      exact not_congr (ih _ _ ha)
  | imp a b ih jh =>
    cases ha : a.subst x t <;> cases hb : b.subst x t <;>
      simp only [subst, ha, hb, Option.pure_def, Option.bind_eq_bind, Option.bind_none,
        Option.bind_some, Option.bind_fun_none, Option.some.injEq, reduceCtorEq] at h
    subst ψ
    exact imp_congr (ih _ _ ha) (jh _ _ hb)
  | all y a ih =>
    by_cases hy : y = x
    · subst y
      simp [subst] at h
      subst ψ
      simp [Holds, Function.update_idem]
    · cases hc : (!a.free x || !(y == t)) with
      | false => simp [subst, hy, hc] at h
      | true =>
        cases ha : a.subst x t with
        | none => simp [subst, hy, hc, ha] at h
        | some b =>
          simp only [subst, hy, ↓reduceIte, hc, ha, Option.map_some, Option.some.injEq] at h
          subst ψ
          apply forall_congr'
          intro z
          refine (ih _ _ ha).trans ?_
          apply congr_holds
          intro k hk
          by_cases hkx : k = x
          · subst k
            have hyt : y ≠ t := by simpa [hk] using hc
            simp [Ne.symm hy, Ne.symm hyt]
          · by_cases hky : k = y <;> simp [hky, hkx, hy]

end Tree

universe v u
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {W V X : D}
variable (S : CategoricalSyntax V (fun _ => ⊥_ D) (fun _ => X) 0)
variable (n : ℕ → (W ⟶ V))
variable (hname : ∀ x y, prod.lift (n x) (n y) ≫ S.decidableVariables.test =
  Two.constant W (x == y))
abbrev Tm (x : ℕ) := n x ≫ S.variableConstructor

def encode : Tree (W ⟶ X) → (W ⟶ S.algebra.a.2)
  | .equal x y => prod.lift (Tm S n x) (Tm S n y) ≫ S.equalityConstructor
  | .atom a => a ≫ NullaryInterpretation.atomFormula S
  | .neg a => encode a ≫ S.negationConstructor
  | .imp a b => prod.lift (encode a) (encode b) ≫ S.implicationConstructor
  | .all x a => prod.lift (n x) (encode a) ≫ S.quantifierConstructor

include hname in
theorem occurs (x : ℕ) (φ : Tree (W ⟶ X)) :
    prod.lift (n x) (encode S n φ ≫ S.formulaOccurrences) ≫
      S.lists.membership S.decidableVariables = Two.constant W (φ.free x) := by
  induction φ with
  | equal a b =>
    simp only [encode, Category.assoc, S.equality_occurrences, prod.lift_map_assoc,
      S.lists.membership_append, Tm, Category.assoc, S.variable_membership,
      hname, Two.binary_constant, Tree.free]
  | atom a =>
    simp [encode, NullaryInterpretation.atom_occurrences, Tree.free,
      S.lists.membership_nil_general]
  | neg a ih => simpa [encode, S.negation_occurrences, Tree.free] using ih
  | imp a b ih jh =>
    simp only [encode, Category.assoc, S.implication_occurrences, prod.lift_map_assoc,
      S.lists.membership_append, ih, jh, Two.binary_constant, Tree.free]
  | all y a ih =>
    simp only [encode, Tree.free, Category.assoc, S.quantifier_membership,
      hname, ih, Two.unary_constant, Two.binary_constant]

end CategoricalEssentialIncompleteness.V46.EndpointSyntax
