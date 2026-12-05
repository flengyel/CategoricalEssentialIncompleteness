/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointSubstitution
public import CategoricalEssentialIncompleteness.V46NullarySyntaxTerms
public import CategoricalEssentialIncompleteness.V46LogicalSchemes

/-! # Truth in the two-element endpoint model

At each component of the fork in Proposition 10.8, a Boolean assignment interprets
equality by identity and interprets each nullary atom by its designated truth value.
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

structure Chart (W : D) where
  names : ℕ ≃ (W ⟶ V)
  test : ∀ x y, prod.lift (names x) (names y) ≫ S.decidableVariables.test =
    Two.constant W (x == y)
  bijective : Function.Bijective (encode S names)
  sum : ∀ A B : D, Function.Bijective (Sum.elim
    (fun a : W ⟶ A => a ≫ (coprod.inl : A ⟶ A ⨿ B))
    (fun b : W ⟶ B => b ≫ (coprod.inr : B ⟶ A ⨿ B)))

namespace Chart

variable {S} (C : Chart S W) (atoms : (W ⟶ X) → Prop)

def terms : ℕ ≃ (W ⟶ S.algebra.a.1) :=
  C.names.trans (NullaryInterpretation.variableIso S).homToEquiv

def formulas : Tree (W ⟶ X) ≃ (W ⟶ S.algebra.a.2) := Equiv.ofBijective _ C.bijective

def P (f : W ⟶ S.algebra.a.2) (ρ : ℕ → Bool) : Prop := (C.formulas.symm f).Holds atoms ρ

def valid (f : W ⟶ S.algebra.a.2) : Prop := ∀ ρ, C.P atoms f ρ

@[simp] theorem P_encode (φ : Tree (W ⟶ X)) (ρ : ℕ → Bool) :
    C.P atoms (encode S C.names φ) ρ ↔ φ.Holds atoms ρ := by
  change (C.formulas.symm (C.formulas φ)).Holds atoms ρ ↔ _
  rw [C.formulas.symm_apply_apply]

theorem P_eq (a b : W ⟶ S.algebra.a.1) (ρ : ℕ → Bool) :
    C.P atoms (prod.lift a b ≫ S.equalityConstructor) ρ ↔
      ρ (C.terms.symm a) = ρ (C.terms.symm b) := by
  obtain ⟨x,rfl⟩ := C.terms.surjective a
  obtain ⟨y,rfl⟩ := C.terms.surjective b
  rw [C.terms.symm_apply_apply, C.terms.symm_apply_apply]
  exact C.P_encode atoms (.equal x y) ρ

theorem P_atom (a : W ⟶ X) (ρ : ℕ → Bool) :
    C.P atoms (a ≫ NullaryInterpretation.atomFormula S) ρ ↔ atoms a :=
  C.P_encode atoms (.atom a) ρ

theorem P_neg (a : W ⟶ S.algebra.a.2) (ρ : ℕ → Bool) :
    C.P atoms (a ≫ S.negationConstructor) ρ ↔ ¬ C.P atoms a ρ := by
  obtain ⟨φ,rfl⟩ := C.bijective.2 a
  rw [C.P_encode]
  exact C.P_encode atoms (.neg φ) ρ

theorem P_imp (a b : W ⟶ S.algebra.a.2) (ρ : ℕ → Bool) :
    C.P atoms (prod.lift a b ≫ S.implicationConstructor) ρ ↔
      (C.P atoms a ρ → C.P atoms b ρ) := by
  obtain ⟨φ,rfl⟩ := C.bijective.2 a
  obtain ⟨ψ,rfl⟩ := C.bijective.2 b
  rw [C.P_encode, C.P_encode]
  exact C.P_encode atoms (.imp φ ψ) ρ

theorem P_all (v : W ⟶ V) (a : W ⟶ S.algebra.a.2) (ρ : ℕ → Bool) :
    C.P atoms (prod.lift v a ≫ S.quantifierConstructor) ρ ↔
      ∀ z : Bool, C.P atoms a (Function.update ρ (C.names.symm v) z) := by
  obtain ⟨x,rfl⟩ := C.names.surjective v
  obtain ⟨φ,rfl⟩ := C.bijective.2 a
  simp only [C.names.symm_apply_apply, C.P_encode]
  exact C.P_encode atoms (.all x φ) ρ

include C in
theorem constants_injective : Function.Injective (Two.constant W : Bool → (W ⟶ Two D)) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · have hh := (C.sum (⊤_ D) (⊤_ D)).1 (a₁ := Sum.inl (terminal.from W))
      (a₂ := Sum.inr (terminal.from W)) h
    cases hh
  · have hh := (C.sum (⊤_ D) (⊤_ D)).1 (a₁ := Sum.inr (terminal.from W))
      (a₂ := Sum.inl (terminal.from W)) h
    cases hh
  · rfl

theorem P_sub_at (f : W ⟶ S.algebra.a.2) (v : W ⟶ V) (t : W ⟶ S.algebra.a.1)
    (g : W ⟶ S.algebra.a.2)
    (hg : prod.lift f (prod.lift v t) ≫ S.formulaSubstitutionOption = g ≫ coprod.inr)
    (ρ : ℕ → Bool) :
    C.P atoms g ρ ↔ C.P atoms f (Function.update ρ (C.names.symm v) (ρ (C.terms.symm t))) := by
  obtain ⟨φ,rfl⟩ := C.bijective.2 f
  obtain ⟨x,rfl⟩ := C.names.surjective v
  obtain ⟨y,rfl⟩ := C.terms.surjective t
  simp only [C.names.symm_apply_apply, C.terms.symm_apply_apply, C.P_encode]
  have h := substitution S C.names C.test x y φ
  change prod.lift _ (param S C.names x y) ≫ S.formulaSubstitutionOption = _ at hg
  rw [h] at hg
  cases hs : φ.subst x y with
  | none =>
    rw [hs] at hg
    have hh := (C.sum (⊤_ D) S.algebra.a.2).1 (a₁ := Sum.inl (terminal.from W))
      (a₂ := Sum.inr g) hg
    cases hh
  | some ψ =>
    rw [hs] at hg
    have hh := (cancel_mono (coprod.inr : S.algebra.a.2 ⟶ OptionSyntax.obj S.algebra.a.2)).mp hg
    change encode S C.names ψ = g at hh
    subst g
    exact (C.P_encode atoms ψ ρ).trans (φ.holds_subst ψ x y atoms ρ hs)

theorem P_absent (f : W ⟶ S.algebra.a.2) (v : W ⟶ V)
    (h : prod.lift v (f ≫ S.formulaOccurrences) ≫ S.lists.membership S.decidableVariables =
      Two.constant W false) (ρ : ℕ → Bool) (z : Bool) :
    C.P atoms f (Function.update ρ (C.names.symm v) z) ↔ C.P atoms f ρ := by
  obtain ⟨φ,rfl⟩ := C.bijective.2 f
  obtain ⟨x,rfl⟩ := C.names.surjective v
  rw [occurs S C.names C.test] at h
  have hh := C.constants_injective h
  simp only [C.P_encode, C.names.symm_apply_apply]
  apply Tree.congr_holds
  intro k hk
  by_cases he : k = x
  · subst k
    simp [hh] at hk
  · simp [he]

end Chart
end CategoricalEssentialIncompleteness.V46.EndpointSyntax
