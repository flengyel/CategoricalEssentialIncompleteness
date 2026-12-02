module

public import CategoricalEssentialIncompleteness.V46RuleStackActionEquations

/-! # Decomposition of inputs to the stack action

An arity summand is covered by the ordered algebra arguments together
with an arbitrary prefix of values. These families still cover all inputs
after adjoining a parameter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable (B : Endofunctor.Algebra R.inference) {U Y P : D} (i : Fin (N+1))

theorem ruleInput_surjective (j : U ⟶ input lists R B i) :
    ruleInput lists R B i (j ≫ algebraArguments lists R B i) (j ≫ liftSuffix lists R B i ≫ prod.fst) = j := by
  apply pullback.hom_ext
  · apply prod.hom_ext
    · simp [ruleInput, algebraArguments, instanceAt]
    · simp [ruleInput, liftSuffix_prefix, stackAt]
  · rw [ruleInput, pullback.lift_snd]
    change (lists B.a.left).withSuffix i _ _ = j ≫ inputWord lists R B i
    rw [show (j ≫ algebraArguments lists R B i) ≫ pullback.snd _ _ = j ≫ liftSuffix lists R B i ≫ prod.snd by
      simp [algebraArguments]]
    have hp : prod.lift (j ≫ liftSuffix lists R B i ≫ prod.fst) (j ≫ liftSuffix lists R B i ≫ prod.snd) =
        j ≫ liftSuffix lists R B i := by apply prod.hom_ext <;> simp
    unfold StableListAlgebra.withSuffix
    rw [hp, Category.assoc, liftSuffix_word]

theorem inputs_ext (f g : inputs lists R B ⟶ Y)
    (h : ∀ i, ∀ {Z : D} (x : Z ⟶ R.ruleObject B.a i) (v : Z ⟶ (lists B.a.left).algebra.carrier),
      ruleInput lists R B i x v ≫ inputInclusion lists R B i ≫ f =
        ruleInput lists R B i x v ≫ inputInclusion lists R B i ≫ g) : f = g := by
  apply Cofan.IsColimit.hom_ext (inputsColimit lists R B)
  intro i
  have hh := h i ((𝟙 _ : input lists R B i ⟶ _) ≫ algebraArguments lists R B i)
    ((𝟙 _ : input lists R B i ⟶ _) ≫ liftSuffix lists R B i ≫ prod.fst)
  rw [ruleInput_surjective, Category.id_comp, Category.id_comp] at hh
  exact hh

theorem parameterInputs_ext (f g : P ⨯ inputs lists R B ⟶ Y)
    (h : ∀ i, ∀ {Z : D} (p : Z ⟶ P) (x : Z ⟶ R.ruleObject B.a i) (v : Z ⟶ (lists B.a.left).algebra.carrier),
      prod.lift p (ruleInput lists R B i x v ≫ inputInclusion lists R B i) ≫ f =
        prod.lift p (ruleInput lists R B i x v ≫ inputInclusion lists R B i) ≫ g) : f = g := by
  let G := constantFamilyFunctor P ⋙ Over.forget P
  let := FiniteSorts.constant_preservesFiniteCoproducts P
  have c := isColimitOfPreserves G (inputsColimit lists R B)
  apply c.hom_ext
  intro j
  let i := j.as
  let k : P ⨯ input lists R B i ⟶ input lists R B i := prod.snd
  have hh := h i (prod.fst : P ⨯ input lists R B i ⟶ P) (k ≫ algebraArguments lists R B i)
    (k ≫ liftSuffix lists R B i ≫ prod.fst)
  rw [ruleInput_surjective] at hh
  have hp : prod.lift (prod.fst : P ⨯ input lists R B i ⟶ P) (k ≫ inputInclusion lists R B i) =
      prod.map (𝟙 P) (inputInclusion lists R B i) := by apply prod.hom_ext <;> simp [k]
  rw [hp] at hh
  exact hh

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
