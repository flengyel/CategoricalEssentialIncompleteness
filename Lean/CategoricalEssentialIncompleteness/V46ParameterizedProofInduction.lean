/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46FiniteInferenceEvaluation
public import CategoricalEssentialIncompleteness.V46FiniteSortPolynomials
public import CategoricalEssentialIncompleteness.V46SliceProductCoordinates
public import CategoricalEssentialIncompleteness.V46DerivationFiniteSupport

/-! # Equations on a derivation algebra in a parameter slice

For a rule presentation of arity at most two, its equalizer subalgebra is
determined by the nullary, unary and binary constructors. In the slice,
each constructor and its children have the same parameter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ParameterizedProofInduction
open DerivationFiniteSupport (ruleConstructor)

section Algebra

variable {D : Type u} [Category.{v} D] [Regular D] [HasFiniteCoproducts D]
variable {F Z : D} (R : RulePresentation F 2) (B : Endofunctor.Algebra R.inference)

private theorem equation (initial : IsInitial B) (f g : B.a.left ⟶ Z)
    (h₀ : ∀ {W : D} (r : W ⟶ R.ruleObject B.a 0),
      (r ≫ ruleConstructor R B 0) ≫ f = (r ≫ ruleConstructor R B 0) ≫ g)
    (h₁ : ∀ {W : D} (r : W ⟶ R.ruleObject B.a 1),
      (r ≫ pullback.snd (R.premises 1) (finitePowerMap B.a.hom 1)) ≫ f =
        (r ≫ pullback.snd _ _) ≫ g →
      (r ≫ ruleConstructor R B 1) ≫ f = (r ≫ ruleConstructor R B 1) ≫ g)
    (h₂ : ∀ {W : D} (r : W ⟶ R.ruleObject B.a 2),
      (r ≫ pullback.snd (R.premises 2) (finitePowerMap B.a.hom 2) ≫ prod.fst) ≫ f =
        (r ≫ pullback.snd _ _ ≫ prod.fst) ≫ g →
      (r ≫ pullback.snd (R.premises 2) (finitePowerMap B.a.hom 2) ≫ prod.snd) ≫ f =
        (r ≫ pullback.snd _ _ ≫ prod.snd) ≫ g →
      (r ≫ ruleConstructor R B 2) ≫ f = (r ≫ ruleConstructor R B 2) ≫ g) : f = g := by
  let e := equalizer.ι f g
  let Q := Over.mk (e ≫ B.a.hom)
  let j : Q ⟶ B.a := Over.homMk e rfl
  have he : j.left ≫ f = j.left ≫ g := equalizer.condition f g
  let t (i : Fin 3) := R.ruleMap j i ≫ ruleConstructor R B i
  have closed (i : Fin 3) : t i ≫ f = t i ≫ g := by
    fin_cases i
    · exact h₀ _
    · apply h₁
      erw [R.ruleMap_snd j 1]
      change (_ ≫ j.left) ≫ f = (_ ≫ j.left) ≫ g
      simp only [Category.assoc, he]
    · apply h₂
      · erw [← Category.assoc (R.ruleMap j 2), R.ruleMap_snd j 2]
        change ((_ ≫ prod.map j.left j.left) ≫ prod.fst) ≫ f =
          ((_ ≫ prod.map j.left j.left) ≫ prod.fst) ≫ g
        simp only [Category.assoc, prod.map_fst_assoc, he]
      · erw [← Category.assoc (R.ruleMap j 2), R.ruleMap_snd j 2]
        change ((_ ≫ prod.map j.left j.left) ≫ prod.snd) ≫ f =
          ((_ ≫ prod.map j.left j.left) ≫ prod.snd) ≫ g
        simp only [Category.assoc, prod.map_snd_assoc, he]
  let A : Endofunctor.Algebra R.inference := {
    a := Q
    str := Over.homMk (Sigma.desc fun i => equalizer.lift (t i) (closed i)) (by
      change Sigma.desc _ ≫ e ≫ B.a.hom = Sigma.desc _
      apply Sigma.hom_ext
      intro i
      have ht : ruleConstructor R B i ≫ B.a.hom = R.ruleConclusion B.a i := by
        change (Sigma.ι _ i ≫ B.str.left) ≫ B.a.hom = _
        rw [Category.assoc, Over.w B.str]
        exact Sigma.ι_comp_desc _ _
      simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, e, equalizer.lift_ι_assoc, t,
        Category.assoc, ht, RulePresentation.ruleConclusion, RulePresentation.ruleMap_fst_assoc]) }
  let m : A ⟶ B := {
    f := j
    h := by
      apply Over.OverMorphism.ext
      change Limits.Sigma.map (R.ruleMap j) ≫ B.str.left = Sigma.desc _ ≫ e
      apply Sigma.hom_ext
      intro i
      simp only [Sigma.ι_map_assoc, Sigma.ι_comp_desc_assoc, e, equalizer.lift_ι]
      rfl }
  have hs : (initial.to A).f.left ≫ e = 𝟙 B.a.left :=
    congrArg (fun k : B ⟶ B => k.f.left) (initial.hom_ext ((initial.to A) ≫ m) (𝟙 B))
  calc f = (initial.to A).f.left ≫ e ≫ f := by rw [← Category.assoc, hs, Category.id_comp]
       _ = (initial.to A).f.left ≫ e ≫ g := by rw [equalizer.condition]
       _ = g := by rw [← Category.assoc, hs, Category.id_comp]

end Algebra

section Parameter

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {F Z : D} (K : D) (R : RulePresentation F 2) (B : Endofunctor.Algebra R.inference)
local instance : Regular (Over K) := RegularSlices.regular K
local instance : PreservesFiniteLimits (constantFamilyFunctor K) :=
  SliceBaseChangeGeometry.constant_preservesFiniteLimits K
local instance : PreservesFiniteCoproducts (constantFamilyFunctor K) :=
  FiniteSorts.constant_preservesFiniteCoproducts K
local notation "G" => constantFamilyFunctor K
local notation "Rᵢ" => FiniteRuleTransport.mappedRules G R

/-- The original proof algebra pulled back along the unique morphism from the
parameter object to the terminal object. -/
abbrev withParameter := FiniteInferenceEvaluation.algebra G R B
local notation "Bᵢ" => withParameter K R B

private theorem mapped_constructor (i : Fin 3) :
    (FiniteRuleTransport.ruleObjectIso G R B.a i).hom ≫ ruleConstructor Rᵢ Bᵢ i =
      (G).map (ruleConstructor R B i) := by
  change _ ≫ Sigma.ι _ i ≫ (FiniteInferenceEvaluation.sumIso G R B.a).inv ≫ (G).map B.str.left =
    (G).map (Sigma.ι _ i ≫ B.str.left)
  rw [← Category.assoc _ (Sigma.ι _ i), ← FiniteInferenceEvaluation.sumIso_iota,
    Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

variable {K}
private abbrev coordinate {U : Over K} {A : D} (r : U ⟶ constantFamily K A) :=
  r.left ≫ (prod.snd : K ⨯ A ⟶ A)

omit [FinitaryExtensive D] in
private theorem coordinate_map {U : Over K} {A C : D} (r : U ⟶ constantFamily K A) (h : A ⟶ C) :
    coordinate (r ≫ (G).map h) = coordinate r ≫ h := by
  change (r.left ≫ prod.map (𝟙 K) h) ≫ prod.snd = _
  rw [Category.assoc, prod.map_snd]
  exact (Category.assoc _ _ _).symm

omit [FinitaryExtensive D] in
private theorem parameterEquation_iff {U : Over K} {A : D}
    (r : U ⟶ constantFamily K A) (f g : K ⨯ A ⟶ Z) :
    r ≫ parameterHom f = r ≫ parameterHom g ↔
      prod.lift U.hom (coordinate r) ≫ f = prod.lift U.hom (coordinate r) ≫ g := by
  have hp : prod.lift U.hom (coordinate r) = r.left := by
    apply prod.hom_ext
    · exact (prod.lift_fst _ _).trans (Over.w r).symm
    · exact prod.lift_snd _ _
  rw [hp]
  constructor
  · intro h
    simpa only [Over.comp_left, Category.assoc, parameterHom_value] using
      congrArg (fun a : U ⟶ constantFamily K Z => a.left ≫ prod.snd) h
  · intro h
    apply constantFamily_hom_ext
    simpa only [Over.comp_left, Category.assoc, parameterHom_value] using h

variable (K)
private abbrev input {U : Over K} (i : Fin 3)
    (r : U ⟶ (Rᵢ).ruleObject (Bᵢ).a i) :=
  r ≫ (FiniteRuleTransport.ruleObjectIso G R B.a i).inv

private theorem input_hom {U : Over K} (i : Fin 3) (r : U ⟶ (Rᵢ).ruleObject (Bᵢ).a i) :
    input K R B i r ≫ (FiniteRuleTransport.ruleObjectIso G R B.a i).hom = r := by
  rw [input, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem constructor_coordinate {U : Over K} (i : Fin 3)
    (r : U ⟶ (Rᵢ).ruleObject (Bᵢ).a i) :
    coordinate (r ≫ ruleConstructor Rᵢ Bᵢ i) =
      coordinate (input K R B i r) ≫ ruleConstructor R B i := by
  have eqn : r ≫ ruleConstructor Rᵢ Bᵢ i = input K R B i r ≫ (G).map (ruleConstructor R B i) := by
    rw [← mapped_constructor, ← Category.assoc, input_hom]
  rw [eqn, coordinate_map]

private theorem unary_coordinate {U : Over K} (r : U ⟶ (Rᵢ).ruleObject (Bᵢ).a 1) :
    coordinate (r ≫ pullback.snd ((Rᵢ).premises 1) (finitePowerMap (Bᵢ).a.hom 1)) =
      coordinate (input K R B 1 r) ≫ pullback.snd (R.premises 1) (finitePowerMap B.a.hom 1) := by
  have h := FiniteRuleTransport.ruleObjectIso_snd G R B.a (1 : Fin 3)
  change _ ≫ _ = (G).map _ ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  have eqn := congrArg (input K R B 1 r ≫ ·) h
  erw [← Category.assoc, input_hom] at eqn
  exact (congrArg coordinate eqn).trans (coordinate_map _ _)

private theorem binary_coordinate {U : Over K} (r : U ⟶ (Rᵢ).ruleObject (Bᵢ).a 2) :
    coordinate (r ≫ pullback.snd ((Rᵢ).premises 2) (finitePowerMap (Bᵢ).a.hom 2) ≫ prod.fst) =
        coordinate (input K R B 2 r) ≫ pullback.snd (R.premises 2) (finitePowerMap B.a.hom 2) ≫ prod.fst ∧
    coordinate (r ≫ pullback.snd ((Rᵢ).premises 2) (finitePowerMap (Bᵢ).a.hom 2) ≫ prod.snd) =
        coordinate (input K R B 2 r) ≫ pullback.snd (R.premises 2) (finitePowerMap B.a.hom 2) ≫ prod.snd := by
  have h := FiniteRuleTransport.ruleObjectIso_snd G R B.a (2 : Fin 3)
  erw [FiniteRuleTransport.powerIso_two] at h
  have eqn := congrArg (input K R B 2 r ≫ ·) h
  erw [← Category.assoc, input_hom] at eqn
  constructor
  · have e : r ≫ pullback.snd _ _ ≫ prod.fst =
          input K R B 2 r ≫ (G).map (pullback.snd (R.premises 2) (finitePowerMap B.a.hom 2) ≫
            (prod.fst : B.a.left ⨯ B.a.left ⟶ B.a.left)) := by
      erw [← Category.assoc, eqn]
      simp only [Category.assoc, Functor.map_comp]
      erw [prodComparison_fst]
      rfl
    exact (congrArg coordinate e).trans (coordinate_map _ _)
  · have e : r ≫ pullback.snd _ _ ≫ prod.snd =
          input K R B 2 r ≫ (G).map (pullback.snd (R.premises 2) (finitePowerMap B.a.hom 2) ≫
            (prod.snd : B.a.left ⨯ B.a.left ⟶ B.a.left)) := by
      erw [← Category.assoc, eqn]
      simp only [Category.assoc, Functor.map_comp]
      erw [prodComparison_snd]
      rfl
    exact (congrArg coordinate e).trans (coordinate_map _ _)

/-- An equation on parameterized derivations follows by checking the three
constructors. The premises and conclusion coexist over the given parameter. -/
theorem induction (initial : IsInitial (withParameter K R B)) (f g : K ⨯ B.a.left ⟶ Z)
    (h₀ : ∀ {W : D} (k : W ⟶ K) (r : W ⟶ R.ruleObject B.a 0),
      prod.lift k (r ≫ ruleConstructor R B 0) ≫ f = prod.lift k (r ≫ ruleConstructor R B 0) ≫ g)
    (h₁ : ∀ {W : D} (k : W ⟶ K) (r : W ⟶ R.ruleObject B.a 1),
      prod.lift k (r ≫ pullback.snd (R.premises 1) (finitePowerMap B.a.hom 1)) ≫ f =
        prod.lift k (r ≫ pullback.snd _ _) ≫ g →
      prod.lift k (r ≫ ruleConstructor R B 1) ≫ f = prod.lift k (r ≫ ruleConstructor R B 1) ≫ g)
    (h₂ : ∀ {W : D} (k : W ⟶ K) (r : W ⟶ R.ruleObject B.a 2),
      prod.lift k (r ≫ pullback.snd (R.premises 2) (finitePowerMap B.a.hom 2) ≫ prod.fst) ≫ f =
        prod.lift k (r ≫ pullback.snd _ _ ≫ prod.fst) ≫ g →
      prod.lift k (r ≫ pullback.snd (R.premises 2) (finitePowerMap B.a.hom 2) ≫ prod.snd) ≫ f =
        prod.lift k (r ≫ pullback.snd _ _ ≫ prod.snd) ≫ g →
      prod.lift k (r ≫ ruleConstructor R B 2) ≫ f = prod.lift k (r ≫ ruleConstructor R B 2) ≫ g) :
    f = g := by
  have eqn : parameterHom f = parameterHom g := by
    apply equation Rᵢ Bᵢ initial
    · intro U r
      apply (parameterEquation_iff _ _ _).mpr
      rw [constructor_coordinate]
      exact h₀ U.hom _
    · intro U r ih
      apply (parameterEquation_iff _ _ _).mpr
      have ht := (parameterEquation_iff _ _ _).mp ih
      erw [unary_coordinate] at ht
      rw [constructor_coordinate]
      exact h₁ U.hom _ ht
    · intro U r ih₁ ih₂
      apply (parameterEquation_iff _ _ _).mpr
      have ht₁ := (parameterEquation_iff _ _ _).mp ih₁
      have ht₂ := (parameterEquation_iff _ _ _).mp ih₂
      erw [(binary_coordinate K R B r).1] at ht₁
      erw [(binary_coordinate K R B r).2] at ht₂
      rw [constructor_coordinate]
      exact h₂ U.hom _ ht₁ ht₂
  simpa only [parameterHom_value] using congrArg (fun a => a.left ≫ prod.snd) eqn

end Parameter

end CategoricalEssentialIncompleteness.V46.ParameterizedProofInduction
