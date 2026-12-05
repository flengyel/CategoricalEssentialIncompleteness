module

public import CategoricalEssentialIncompleteness.V46PathActionParameterEvaluation
public import CategoricalEssentialIncompleteness.V46PathCompositionAction

/-! # Equivariant morphisms for actions of a fixed graph -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
namespace StableListAlgebra
variable {E U P : D} (L : StableListAlgebra E)

theorem mapAt_projection (x : U ⟶ P) (w : U ⟶ L.algebra.carrier) :
    L.mapAt L prod.snd x w = w := by
  have h : L.mapAt L prod.snd (prod.fst : P ⨯ L.algebra.carrier ⟶ _) prod.snd = prod.snd := by
    apply L.hom_ext_of_nil_cons
    · intro Z y
      simp only [comp_mapAt, prod.lift_fst, prod.lift_snd]
      exact L.mapAt_empty L prod.snd y
    · intro Z y e w ih
      simp only [comp_mapAt, prod.lift_fst, prod.lift_snd] at ih ⊢
      change L.mapAt L prod.snd y (L.consEntry e w) = L.consEntry e w
      rw [mapAt_cons, prod.lift_snd, ih]
  simpa only [comp_mapAt, prod.lift_fst, prod.lift_snd] using congrArg (prod.lift x w ≫ ·) h

end StableListAlgebra
namespace InternalGraphPaths
open Action
variable {E V I J U : D} {s t : E ⟶ V} {ρ : I ⟶ V} {σ : J ⟶ V}
variable (L : StableListAlgebra E) (M : StableListAlgebra V) (A : Action s t ρ) (B : Action s t σ)

def identityGraph (s t : E ⟶ V) : GraphMap (⊤_ D) s t s t where
  edge := prod.snd
  vertex := prod.snd
  source := by simp
  target := by simp

theorem identityGraph_image (z : U ⟶ ⊤_ D) (p : U ⟶ paths L M s t) :
    (identityGraph s t).image L M L M z p = p := by
  apply hom_ext L M s t
  · simp [GraphMap.vertexAt, identityGraph]
  · simp [GraphMap.vertexAt, identityGraph]
  · rw [GraphMap.image_word, identityGraph, L.mapAt_projection]

structure Action.Hom where
  map : I ⟶ J
  over : map ≫ σ = ρ
  step : ∀ {Z : D} (e : Z ⟶ E) (i : Z ⟶ I) (h : e ≫ s = i ≫ ρ),
    A.applyEdge e i h ≫ map = B.applyEdge e (i ≫ map) (by rw [Category.assoc, over, h])

theorem Action.Hom.evaluate (r : A.Hom B) (p : U ⟶ paths L M s t) (i : U ⟶ I)
    (h : p ≫ source L M s t = i ≫ ρ) :
    Action.evaluate L M A p i h ≫ r.map = Action.evaluate L M B p (i ≫ r.map) (by rw [Category.assoc, r.over, h]) := by
  let F : ActionMap (identityGraph s t) ρ σ := ⟨prod.snd ≫ r.map, by simp [identityGraph, r.over]⟩
  have he : F.PreservesSteps A B := by
    intro Z x e a hx
    simpa only [ActionMap.stateAt, F, prod.lift_snd_assoc, GraphMap.edgeAt, identityGraph, prod.lift_snd] using r.step e a hx
  have he' := ActionMap.evaluate_natural L M L M F A B he (terminal.from _) p i h
  simp only [ActionMap.stateAt, F, prod.lift_snd_assoc, identityGraph_image] at he'
  exact he'

theorem Action.observable (f : I ⟶ J)
    (preserved : ∀ {Z : D} (e : Z ⟶ E) (i : Z ⟶ I) (h : e ≫ s = i ≫ ρ), A.applyEdge e i h ≫ f = i ≫ f)
    (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ source L M s t = i ≫ ρ) :
    Action.evaluate L M A p i h ≫ f = i ≫ f := by
  have ha : advance L M A ≫ value L M ≫ f = value L M ≫ f := by
    apply L.eq_of_casesOver (remainingWord L M)
    · intro Z a hw
      rw [← Category.assoc, advance_empty L M A a hw]
    · intro Z a e w hw
      rw [← Category.assoc, advance_cons L M A a e w hw, ← Category.assoc]
      change (makeRun L M _ (A.applyEdge e (a ≫ value L M) _) _ ≫ value L M) ≫ f = _
      rw [make_value, preserved, Category.assoc]
  let a := makeRun L M p i h
  change (a ≫ actPath L M A) ≫ f = _
  rw [comp_actPath, Category.assoc]
  exact (L.iterate_natural (advance L M A) (𝟙 _) (value L M ≫ f) (ha.trans (Category.comp_id _).symm) a _).trans
    ((L.iterate_id _ _).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (make_value L M p i h))))

end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
