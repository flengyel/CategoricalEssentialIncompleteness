/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointModel
public import CategoricalEssentialIncompleteness.V46ModelSubstitutionSoundness
public import CategoricalEssentialIncompleteness.V46ModelQuantifierSoundness

/-! # Validity of the logical axioms and rules

Under every variable assignment in the two-element model of Proposition 10.8, the
Hilbert axioms hold. Generalization and detachment preserve validity.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.EndpointSyntax.Chart

universe v u
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {W V X : D} {S : CategoricalSyntax V (fun _ => ⊥_ D) (fun _ => X) 0}
variable (C : Chart S W) (atoms : (W ⟶ X) → Prop)
local notation "G" => coyoneda.obj (Opposite.op W)

omit [FinitaryExtensive D] in
private theorem pair_eta {A B : D} (q : W ⟶ A ⨯ B) :
    prod.lift (q ≫ prod.fst) (q ≫ prod.snd) = q := by
  apply prod.hom_ext <;> simp

theorem P_imp_input (q : W ⟶ S.algebra.a.2 ⨯ S.algebra.a.2) (ρ : ℕ → Bool) :
    C.P atoms (q ≫ S.implicationConstructor) ρ ↔
      (C.P atoms (q ≫ prod.fst) ρ → C.P atoms (q ≫ prod.snd) ρ) := by
  simpa only [pair_eta] using C.P_imp atoms (q ≫ prod.fst) (q ≫ prod.snd) ρ

theorem P_all_input (q : W ⟶ V ⨯ S.algebra.a.2) (ρ : ℕ → Bool) :
    C.P atoms (q ≫ S.quantifierConstructor) ρ ↔
      ∀ z : Bool, C.P atoms (q ≫ prod.snd) (Function.update ρ (C.names.symm (q ≫ prod.fst)) z) := by
  simpa only [pair_eta] using C.P_all atoms (q ≫ prod.fst) (q ≫ prod.snd) ρ

theorem P_eq_input (q : W ⟶ S.algebra.a.1 ⨯ S.algebra.a.1) (ρ : ℕ → Bool) :
    C.P atoms (q ≫ S.equalityConstructor) ρ ↔
      ρ (C.terms.symm (q ≫ prod.fst)) = ρ (C.terms.symm (q ≫ prod.snd)) := by
  simpa only [pair_eta] using C.P_eq atoms (q ≫ prod.fst) (q ≫ prod.snd) ρ

theorem P_admissible (a : W ⟶ S.admissibleSubstitution) (ρ : ℕ → Bool) :
    let q := a ≫ S.admissibleInclusion
    C.P atoms (a ≫ S.formulaSubstitution) ρ ↔
      C.P atoms (q ≫ prod.fst) (Function.update ρ (C.names.symm ((q ≫ prod.snd) ≫ prod.fst))
        (ρ (C.terms.symm ((q ≫ prod.snd) ≫ prod.snd)))) := by
  apply C.P_sub_at
  dsimp only [CategoricalSyntax.substitutionParameters] at *
  rw [pair_eta, pair_eta, Category.assoc, S.formulaSubstitution_square, Category.assoc]

theorem valid_one (q : W ⟶ S.algebra.a.2 ⨯ S.algebra.a.2) :
    C.valid atoms (q ≫ S.hilbertOne) := by
  intro ρ
  exact ModelLogicalSoundness.valid_one G S.implicationConstructor
    (fun f => C.P atoms f ρ) (fun r => C.P_imp_input atoms r ρ) q

theorem valid_two (q : W ⟶ (S.algebra.a.2 ⨯ S.algebra.a.2) ⨯ S.algebra.a.2) :
    C.valid atoms (q ≫ S.hilbertTwo) := by
  intro ρ
  exact ModelLogicalSoundness.valid_two G S.implicationConstructor
    (fun f => C.P atoms f ρ) (fun r => C.P_imp_input atoms r ρ) q

theorem valid_three (q : W ⟶ S.algebra.a.2 ⨯ S.algebra.a.2) :
    C.valid atoms (q ≫ S.hilbertThree) := by
  intro ρ
  exact ModelLogicalSoundness.valid_three G S.implicationConstructor
    (fun f => C.P atoms f ρ) (fun r => C.P_imp_input atoms r ρ) S.negationConstructor
    (fun f => C.P_neg atoms f ρ) q

theorem valid_instantiation (q : W ⟶ S.instantiationParameters) :
    C.valid atoms (q ≫ S.hilbertInstantiation) :=
  ModelSubstitutionSoundness.valid_instantiation G S C.names.symm (fun t ρ => ρ (C.terms.symm t))
    (C.P atoms) (C.P_admissible atoms) (C.P_imp_input atoms) (C.P_all_input atoms) q

theorem valid_equality (q : W ⟶ S.equalitySchemeParameters) :
    C.valid atoms (q ≫ S.hilbertEquality) :=
  ModelSubstitutionSoundness.valid_equality G S C.names.symm (fun t ρ => ρ (C.terms.symm t))
    (C.P atoms) (C.P_admissible atoms) (C.P_imp_input atoms) (C.P_eq_input atoms) q

theorem valid_distribution (r : W ⟶ S.distributionParameters) :
    C.valid atoms (r ≫ S.hilbertDistribution) := by
  let q := r ≫ S.distributionInclusion
  have h : prod.lift (q ≫ prod.fst) ((q ≫ prod.snd ≫ prod.fst) ≫ S.formulaOccurrences) ≫
      S.lists.membership S.decidableVariables = Two.constant W false := by
    have hh := congrArg (fun k => r ≫ k) S.distribution_absence
    simpa [CategoricalSyntax.distributionAbsence, q, Category.assoc,
      prod.comp_lift_assoc] using hh
  change ∀ ρ, C.P atoms (r ≫ S.distributionInclusion ≫ _) ρ
  rw [← Category.assoc]
  apply ModelQuantifierSoundness.valid_distribution G C.names.symm S.implicationConstructor
    S.quantifierConstructor (C.P atoms) (C.P_imp_input atoms) (C.P_all_input atoms) q
  intro ρ z
  apply C.P_absent atoms
  change prod.lift (q ≫ prod.fst) (((q ≫ prod.snd) ≫ prod.fst) ≫ S.formulaOccurrences) ≫ _ = _
  simpa only [Category.assoc] using h

theorem valid_reflexivity (t : W ⟶ S.algebra.a.1) : C.valid atoms (t ≫ S.hilbertReflexivity) := by
  intro ρ
  unfold CategoricalSyntax.hilbertReflexivity
  rw [← Category.assoc, prod.comp_lift]
  simp only [Category.comp_id, C.P_eq]

include C in
theorem copair {A B Y : D} (f : A ⟶ Y) (g : B ⟶ Y) (Q : (W ⟶ Y) → Prop)
    (hf : ∀ a : W ⟶ A, Q (a ≫ f)) (hg : ∀ b : W ⟶ B, Q (b ≫ g))
    (q : W ⟶ A ⨿ B) : Q (q ≫ coprod.desc f g) := by
  obtain ⟨s,hs⟩ := (C.sum A B).2 q
  cases s with
  | inl a =>
    change a ≫ coprod.inl = q at hs
    subst q
    simpa using hf a
  | inr b =>
    change b ≫ coprod.inr = q at hs
    subst q
    simpa using hg b

theorem valid_logical (q : W ⟶ S.logicalParameters) : C.valid atoms (q ≫ S.logicalAxioms) := by
  unfold CategoricalSyntax.logicalAxioms
  apply C.copair
  · intro q
    apply C.copair
    · intro q
      apply C.copair
      · intro q
        apply C.copair
        · intro q
          apply C.copair
          · intro q
            apply C.copair _ _ _ (C.valid_one atoms) (C.valid_two atoms)
          · exact C.valid_three atoms
        · exact C.valid_instantiation atoms
      · exact C.valid_distribution atoms
    · exact C.valid_reflexivity atoms
  · exact C.valid_equality atoms

theorem valid_generalization (q : W ⟶ V ⨯ S.algebra.a.2) (h : C.valid atoms (q ≫ prod.snd)) :
    C.valid atoms (q ≫ S.quantifierConstructor) :=
  fun ρ => (C.P_all_input atoms q ρ).mpr (fun _ => h _)

theorem valid_detachment (q : W ⟶ S.algebra.a.2 ⨯ S.algebra.a.2)
    (ha : C.valid atoms (q ≫ prod.fst)) (hi : C.valid atoms (q ≫ S.implicationConstructor)) :
    C.valid atoms (q ≫ prod.snd) :=
  fun ρ => ((C.P_imp_input atoms q ρ).mp (hi ρ)) (ha ρ)

end CategoricalEssentialIncompleteness.V46.EndpointSyntax.Chart
