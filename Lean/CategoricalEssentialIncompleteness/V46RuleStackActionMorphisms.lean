module

public import CategoricalEssentialIncompleteness.V46RuleStackInputCases
public import CategoricalEssentialIncompleteness.V46GraphActionParameters

/-! # Checking a morphism of stack actions on the arity summands -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
open InternalGraphPaths

namespace InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D]
variable {E V I U Z : D} {s t : E ⟶ V} {ρ : I ⟶ V} (A : Action s t ρ)

theorem Action.comp_applyEdge (k : Z ⟶ U) (e : U ⟶ E) (i : U ⟶ I) (h : e ≫ s = i ≫ ρ) :
    k ≫ A.applyEdge e i h = A.applyEdge (k ≫ e) (k ≫ i) (by simp [h]) := by
  unfold Action.applyEdge
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

theorem Action.applyEdge_congr {e e' : U ⟶ E} {i i' : U ⟶ I} (he : e = e') (hi : i = i') {h h'} :
    A.applyEdge e i h = A.applyEdge e' i' h' := by subst e'; subst i'; rfl

@[simp] theorem GraphMap.comp_edgeAt {E' V' P : D} {s' t' : E' ⟶ V'} (G : GraphMap P s t s' t')
    (k : Z ⟶ U) (x : U ⟶ P) (e : U ⟶ E) :
    k ≫ G.edgeAt x e = G.edgeAt (k ≫ x) (k ≫ e) := by simp [GraphMap.edgeAt, prod.comp_lift_assoc]

end InternalGraphPaths
namespace RuleStackPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable (B : Endofunctor.Algebra R.inference) {U P E V I : D} {s t : E ⟶ V} {σ : I ⟶ V}

def labeledInput (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) :=
  ruleInput lists R B i x v ≫ inputInclusion lists R B i

@[simp, reassoc] theorem labeledInput_edge (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) (v) :
    labeledInput lists R B i x v ≫ pullback.fst _ _ =
      ruleEdge lists R i (x ≫ pullback.fst _ _) (v ≫ labels lists R B) := by
  simp [labeledInput, ruleInput, ruleEdge, inputInclusion_fst]

@[simp, reassoc] theorem labeledInput_word (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) (v) :
    labeledInput lists R B i x v ≫ pullback.snd _ _ = (lists B.a.left).withSuffix i v (x ≫ pullback.snd _ _) := by
  simp [labeledInput]

@[simp, reassoc] theorem labeledInput_act (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) (v) :
    labeledInput lists R B i x v ≫ (action lists R B).act =
      (lists B.a.left).concat v ((x ≫ operation R B i) ≫ (lists B.a.left).singleton) := by
  have hi : inputInclusion lists R B i ≫ (action lists R B).act = edgeAction lists R B i :=
    Cofan.IsColimit.fac (inputsColimit lists R B) (edgeAction lists R B) i
  rw [labeledInput, Category.assoc, hi, edgeAction_ruleInput]

variable {G : GraphMap P (source lists R) (target lists R) s t}
variable (K : ActionMap G (labels lists R B) σ) (C : Action s t σ)

def edgeImage (x : U ⟶ P) (a : U ⟶ inputs lists R B) : U ⟶ I :=
  C.applyEdge (G.edgeAt x (a ≫ pullback.fst _ _)) (K.stateAt x (a ≫ pullback.snd _ _)) (by
    simp only [GraphMap.edgeAt_source, ActionMap.stateAt_over, Category.assoc, pullback.condition])

theorem comp_edgeImage {Z : D} (k : Z ⟶ U) (x : U ⟶ P) (a : U ⟶ inputs lists R B) :
    k ≫ edgeImage lists R B K C x a = edgeImage lists R B K C (k ≫ x) (k ≫ a) := by
  rw [edgeImage, Action.comp_applyEdge]
  apply C.applyEdge_congr <;> simp

theorem preservesSteps_of_rules
    (h : ∀ i, ∀ {Z : D} (p : Z ⟶ P) (x : Z ⟶ R.ruleObject B.a i) (v : Z ⟶ (lists B.a.left).algebra.carrier),
      K.stateAt p ((lists B.a.left).concat v ((x ≫ operation R B i) ≫ (lists B.a.left).singleton)) =
      edgeImage lists R B K C p (labeledInput lists R B i x v)) : K.PreservesSteps (action lists R B) C := by
  let f := K.stateAt (prod.fst : P ⨯ inputs lists R B ⟶ _) (prod.snd ≫ (action lists R B).act)
  let g := edgeImage lists R B K C (prod.fst : P ⨯ inputs lists R B ⟶ _) prod.snd
  have he : f = g := by
    apply parameterInputs_ext lists R B
    intro i Z p x v
    change prod.lift p (labeledInput lists R B i x v) ≫ f = prod.lift p (labeledInput lists R B i x v) ≫ g
    simpa only [f, g, ActionMap.comp_stateAt, comp_edgeImage, prod.lift_fst, prod.lift_snd,
      prod.lift_snd_assoc, labeledInput_act] using h i p x v
  intro Z p e i h₀
  let a := pullback.lift e i h₀
  have eq := congrArg (prod.lift p a ≫ ·) he
  simp only [f, g, ActionMap.comp_stateAt, comp_edgeImage, prod.lift_fst, prod.lift_snd, prod.lift_snd_assoc] at eq
  apply eq.trans
  unfold edgeImage
  apply C.applyEdge_congr <;> simp [a]

end RuleStackPaths
end CategoricalEssentialIncompleteness.V46
