/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CategoricalListLaws
public import CategoricalEssentialIncompleteness.V46FiniteSupportDerivation

/-! # Conjunction over the list of signed axiom indices in Appendix A.7 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {X Y P Z : D} (L : StableListAlgebra X)

theorem fold_at_nil (n : P ⟶ Z) (c : P ⨯ (X ⨯ Z) ⟶ Z) {W : D} (p : W ⟶ P) :
    prod.lift p (terminal.from W ≫ L.algebra.nil) ≫ L.parameterFold n c = p ≫ n := by
  simpa [StableListAlgebra.parameterNil, prod.comp_lift, prod.comp_lift_assoc, Category.assoc]
    using congrArg (fun k => p ≫ k) (L.parameterFold_nil n c)

theorem fold_at_cons (n : P ⟶ Z) (c : P ⨯ (X ⨯ Z) ⟶ Z) {W : D}
    (p : W ⟶ P) (x : W ⟶ X) (t : W ⟶ L.algebra.carrier) :
    prod.lift p (prod.lift x t ≫ L.algebra.cons) ≫ L.parameterFold n c =
      prod.lift p (prod.lift x (prod.lift p t ≫ L.parameterFold n c)) ≫ c := by
  simpa [StableListAlgebra.parameterCons, StableListAlgebra.parameterRec,
    prod.comp_lift, prod.comp_lift_assoc, Category.assoc] using
    congrArg (fun k => prod.lift p (prod.lift x t) ≫ k) (L.parameterFold_cons n c)

/-- An equation on an initial list algebra holds if it holds at the empty
list and its equalizer is closed under adjoining a head. -/
private theorem listEquation {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasFiniteCoproducts C] {A Z : C} (B : ListAlgebra A) (initial : IsInitial B.asAlgebra)
    (f g : B.carrier ⟶ Z) (hn : B.nil ≫ f = B.nil ≫ g)
    (hc : ∀ {W : C} (x : W ⟶ A) (t : W ⟶ B.carrier), t ≫ f = t ≫ g →
      (prod.lift x t ≫ B.cons) ≫ f = (prod.lift x t ≫ B.cons) ≫ g) : f = g := by
  let i := equalizer.ι f g
  let c := prod.lift (prod.fst : A ⨯ equalizer f g ⟶ A) (prod.snd ≫ i) ≫ B.cons
  have ec : c ≫ f = c ≫ g := hc _ _ (by
    simp only [Category.assoc]
    exact congrArg (fun k => prod.snd ≫ k) (equalizer.condition f g))
  let E : ListAlgebra A := {
    carrier := equalizer f g
    nil := equalizer.lift B.nil hn
    cons := equalizer.lift c ec }
  let m : E.asAlgebra ⟶ B.asAlgebra := {
    f := i
    h := by
      apply coprod.hom_ext
      · simp [ListAlgebra.asAlgebra, listFunctor, E, i]
      · simp [ListAlgebra.asAlgebra, listFunctor, E, i, c]
        congr 1
        apply prod.hom_ext <;> simp }
  have : IsIso i := initial_algebra_monic_induction _ B.asAlgebra initial E.asAlgebra m
  exact (cancel_epi i).mp (equalizer.condition f g)

omit [FinitaryExtensive D] in
private theorem over_pair {W : Over P} {Y : D} (k : W ⟶ constantFamily P Y) :
    prod.lift W.hom (k.left ≫ prod.snd) = k.left := by
  apply prod.hom_ext
  · exact (prod.lift_fst _ _).trans (Over.w k).symm
  · simp

omit [FinitaryExtensive D] in
private theorem over_value_eq {W : Over P} {A : D} (k : W ⟶ constantFamily P A)
    (f g : P ⨯ A ⟶ Z) :
    k ≫ parameterHom f = k ≫ parameterHom g ↔ k.left ≫ f = k.left ≫ g := by
  constructor
  · intro h
    simpa only [Over.comp_left, Category.assoc, parameterHom_value] using
      congrArg (fun a : W ⟶ constantFamily P Z => a.left ≫ prod.snd) h
  · intro h
    apply Over.OverMorphism.ext
    apply prod.hom_ext
    · exact (Over.w (k ≫ parameterHom f)).trans (Over.w (k ≫ parameterHom g)).symm
    · simpa only [Over.comp_left, Category.assoc, parameterHom_value] using h

/-- Induction for an equation in a list and a parameter. The cons step may
use the equation on the tail after any change of parameter. -/
theorem parameterListEquation (f g : P ⨯ L.algebra.carrier ⟶ Z)
    (hn : ∀ {W : D} (p : W ⟶ P),
      prod.lift p (terminal.from W ≫ L.algebra.nil) ≫ f =
        prod.lift p (terminal.from W ≫ L.algebra.nil) ≫ g)
    (hc : ∀ {W : D} (p : W ⟶ P) (x : W ⟶ X) (t : W ⟶ L.algebra.carrier),
      prod.lift p t ≫ f = prod.lift p t ≫ g →
      prod.lift p (prod.lift x t ≫ L.algebra.cons) ≫ f =
        prod.lift p (prod.lift x t ≫ L.algebra.cons) ≫ g) : f = g := by
  have eqn : parameterHom f = parameterHom g := by
    apply listEquation (L.algebra.withParameters P) (L.stable P)
    · apply (over_value_eq _ f g).mpr
      exact hn _
    · intro W x t ih
      apply (over_value_eq _ f g).mpr
      have ht := (over_value_eq t f g).mp ih
      have he := hc W.hom (x.left ≫ prod.snd) (t.left ≫ prod.snd)
        (by rwa [over_pair])
      let j := prod.lift x t
      have hx : j.left ≫ (prod.fst : constantFamily P X ⨯ constantFamily P L.algebra.carrier ⟶ _).left =
          x.left := by
        change (j ≫ prod.fst).left = _
        rw [show j ≫ prod.fst = x from prod.lift_fst _ _]
      have hw : j.left ≫ (prod.snd : constantFamily P X ⨯ constantFamily P L.algebra.carrier ⟶ _).left =
          t.left := by
        change (j ≫ prod.snd).left = _
        rw [show j ≫ prod.snd = t from prod.lift_snd _ _]
      have cons : (j ≫ (L.algebra.withParameters P).cons).left =
          prod.lift W.hom (prod.lift (x.left ≫ prod.snd) (t.left ≫ prod.snd) ≫ L.algebra.cons) := by
        apply prod.hom_ext
        · exact (Over.w _).trans (prod.lift_fst _ _).symm
        · simp only [Over.comp_left, ListAlgebra.withParameters, Over.homMk_left,
            Category.assoc, prod.lift_snd]
          rw [prod.comp_lift_assoc]
          simp only [← Category.assoc, hx, hw]
      change (j ≫ (L.algebra.withParameters P).cons).left ≫ f =
        (j ≫ (L.algebra.withParameters P).cons).left ≫ g
      rw [cons]
      exact he
  simpa only [parameterHom_value] using
    congrArg (fun k : constantFamily P L.algebra.carrier ⟶ constantFamily P Z => k.left ≫ prod.snd) eqn

/-- The conjunction of a Boolean test on the entries of a list. -/
def allEntries (test : P ⨯ X ⟶ Two D) : P ⨯ L.algebra.carrier ⟶ Two D :=
  L.parameterFold (Two.constant P true)
    (Two.binary Bool.and (prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ test) (prod.snd ≫ prod.snd))

@[simp] theorem allEntries_nil (test : P ⨯ X ⟶ Two D) {W : D} (p : W ⟶ P) :
    prod.lift p (terminal.from W ≫ L.algebra.nil) ≫ allEntries L test = Two.constant W true := by
  simp [allEntries, fold_at_nil]

@[simp] theorem allEntries_cons (test : P ⨯ X ⟶ Two D) {W : D}
    (p : W ⟶ P) (x : W ⟶ X) (t : W ⟶ L.algebra.carrier) :
    prod.lift p (prod.lift x t ≫ L.algebra.cons) ≫ allEntries L test =
      (prod.lift p x ≫ test) ⊓ (prod.lift p t ≫ allEntries L test) := by
  simp [allEntries, fold_at_cons, Two.comp_binary, prod.comp_lift_assoc]

@[simp] theorem append_at_nil {W : D} (t : W ⟶ L.algebra.carrier) :
    prod.lift (terminal.from W ≫ L.algebra.nil) t ≫ L.append = t := by
  change prod.lift _ t ≫ prod.lift prod.snd prod.fst ≫ L.appendParameterValue = t
  simp [prod.comp_lift_assoc]

@[simp] theorem append_at_cons {W : D} (x : W ⟶ X) (u t : W ⟶ L.algebra.carrier) :
    prod.lift (prod.lift x u ≫ L.algebra.cons) t ≫ L.append =
      prod.lift x (prod.lift u t ≫ L.append) ≫ L.algebra.cons := by
  change prod.lift _ t ≫ prod.lift prod.snd prod.fst ≫ L.appendParameterValue =
    prod.lift x (prod.lift u t ≫ prod.lift prod.snd prod.fst ≫ L.appendParameterValue) ≫ _
  simp [prod.comp_lift_assoc]

/-- Testing a concatenation amounts to testing each of the two lists. -/
theorem allEntries_append (test : P ⨯ X ⟶ Two D) {W : D} (p : W ⟶ P)
    (u v : W ⟶ L.algebra.carrier) :
    prod.lift p (prod.lift u v ≫ L.append) ≫ allEntries L test =
      (prod.lift p u ≫ allEntries L test) ⊓ (prod.lift p v ≫ allEntries L test) := by
  let B := P ⨯ L.algebra.carrier
  let f : B ⨯ L.algebra.carrier ⟶ Two D :=
    prod.lift (prod.fst ≫ prod.fst) (prod.lift prod.snd (prod.fst ≫ prod.snd) ≫ L.append) ≫
      allEntries L test
  let g : B ⨯ L.algebra.carrier ⟶ Two D :=
    (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ allEntries L test) ⊓
      (prod.fst ≫ allEntries L test)
  have hf {Y : D} (b : Y ⟶ B) (l : Y ⟶ L.algebra.carrier) :
      prod.lift b l ≫ f =
        prod.lift (b ≫ prod.fst) (prod.lift l (b ≫ prod.snd) ≫ L.append) ≫ allEntries L test := by
    simp [f, prod.comp_lift_assoc]
  have hg {Y : D} (b : Y ⟶ B) (l : Y ⟶ L.algebra.carrier) :
      prod.lift b l ≫ g =
        (prod.lift (b ≫ prod.fst) l ≫ allEntries L test) ⊓ (b ≫ allEntries L test) := by
    simp [g, Two.comp_binary, prod.comp_lift_assoc]
  have eqn : f = g := by
    apply parameterListEquation L
    · intro Y b
      rw [hf, hg, append_at_nil, allEntries_nil]
      change prod.lift (b ≫ prod.fst) (b ≫ prod.snd) ≫ _ = ⊤ ⊓ _
      rw [parameterPair_eta, top_inf_eq]
    · intro Y b x t ih
      rw [hf, hg] at ih ⊢
      rw [append_at_cons, allEntries_cons, allEntries_cons, ih, inf_assoc]
  have h := congrArg (fun k => prod.lift (prod.lift p v) u ≫ k) eqn
  simpa only [hf, hg, prod.lift_fst, prod.lift_snd] using h

abbrev emptyList (W : D) := terminal.from W ≫ L.algebra.nil
abbrev consList {W : D} (x : W ⟶ X) (s : W ⟶ L.algebra.carrier) :=
  prod.lift x s ≫ L.algebra.cons

/-- Induction on a list for a natural equation of generalized elements. -/
theorem listEquationAt
    (F G : ∀ {W : D}, (W ⟶ P) → (W ⟶ L.algebra.carrier) → (W ⟶ Z))
    (hf : ∀ {U W : D} (k : U ⟶ W) (p : W ⟶ P) (t : W ⟶ L.algebra.carrier),
      k ≫ F p t = F (k ≫ p) (k ≫ t))
    (hg : ∀ {U W : D} (k : U ⟶ W) (p : W ⟶ P) (t : W ⟶ L.algebra.carrier),
      k ≫ G p t = G (k ≫ p) (k ≫ t))
    (hn : ∀ {W : D} (p : W ⟶ P), F p (emptyList L W) = G p (emptyList L W))
    (hc : ∀ {W : D} (p : W ⟶ P) (x : W ⟶ X) (t : W ⟶ L.algebra.carrier),
      F p t = G p t → F p (consList L x t) = G p (consList L x t))
    {W : D} (p : W ⟶ P) (t : W ⟶ L.algebra.carrier) : F p t = G p t := by
  let f := F (prod.fst : P ⨯ L.algebra.carrier ⟶ P) prod.snd
  let g := G (prod.fst : P ⨯ L.algebra.carrier ⟶ P) prod.snd
  have ef {A : D} (a : A ⟶ P) (s : A ⟶ L.algebra.carrier) :
      prod.lift a s ≫ f = F a s := by simp only [f, hf, prod.lift_fst, prod.lift_snd]
  have eg {A : D} (a : A ⟶ P) (s : A ⟶ L.algebra.carrier) :
      prod.lift a s ≫ g = G a s := by simp only [g, hg, prod.lift_fst, prod.lift_snd]
  have h : f = g := by
    apply parameterListEquation L
    · intro A a
      rw [ef, eg]
      exact hn a
    · intro A a x s ih
      rw [ef, eg] at ih ⊢
      exact hc a x s ih
  exact (ef p t).symm.trans ((congrArg (fun k => prod.lift p t ≫ k) h).trans (eg p t))

theorem allEntries_of_universal (test : P ⨯ X ⟶ Two D) {W : D} (p : W ⟶ P)
    (t : W ⟶ L.algebra.carrier)
    (h : ∀ {Z : D} (k : Z ⟶ W) (x : Z ⟶ X), prod.lift (k ≫ p) x ≫ test = Two.constant Z true) :
    prod.lift p t ≫ allEntries L test = Two.constant W true := by
  let F {Z : D} (k : Z ⟶ W) (s : Z ⟶ L.algebra.carrier) :=
    prod.lift (k ≫ p) s ≫ allEntries L test
  have eqn : F (𝟙 W) t = Two.constant W true := by
    apply listEquationAt L (fun {_} => F) (fun {Z} _ _ => Two.constant Z true)
    · intros; simp [F, prod.comp_lift_assoc, Category.assoc]
    · intros; simp
    · intros; simp [F, emptyList]
    · intro Z k x s ih
      change prod.lift (k ≫ p) (prod.lift x s ≫ L.algebra.cons) ≫ allEntries L test = _
      rw [allEntries_cons, h k x, show prod.lift (k ≫ p) s ≫ allEntries L test = _ from ih]
      exact inf_idem _
  simpa [F] using eqn

end CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency
