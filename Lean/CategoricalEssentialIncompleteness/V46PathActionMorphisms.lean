module

public import CategoricalEssentialIncompleteness.V46ComposedPathActions

/-! # Morphisms of graph actions commute with evaluation along paths -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths.Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V I J U : D} (L : StableListAlgebra E) (M : StableListAlgebra V)
variable {s t : E ⟶ V} {ρ : I ⟶ V} {σ : J ⟶ V}
variable (A : Action s t ρ) (B : Action s t σ) (f : I ⟶ J) (hf : f ≫ σ = ρ)

def mapRun : Run L M (s := s) (t := t) ρ ⟶ Run L M (s := s) (t := t) σ :=
  makeRun L M (remaining L M) (value L M ≫ f) (by rw [remaining_source, Category.assoc, hf])

@[simp, reassoc] theorem mapRun_remaining : mapRun L M f hf ≫ remaining L M = remaining L M (s := s) (t := t) := by
  simp [mapRun]
@[simp, reassoc] theorem mapRun_value : mapRun L M f hf ≫ value L M = value L M (s := s) (t := t) ≫ f := by
  simp [mapRun]

/-- A state morphism preserving the graph action preserves the step on remaining paths. -/
theorem mapRun_advance
    (ha : ∀ {Z : D} (e : Z ⟶ E) (i : Z ⟶ I) (h : e ≫ s = i ≫ ρ),
      A.applyEdge e i h ≫ f = B.applyEdge e (i ≫ f) (by simpa [hf] using h)) :
    advance L M A ≫ mapRun L M f hf = mapRun L M f hf ≫ advance L M B := by
  apply L.eq_of_casesOver (remainingWord L M)
  · intro Z a h
    rw [← Category.assoc, advance_empty L M A a h, ← Category.assoc]
    apply (advance_empty L M B _ _).symm
    simpa [remainingWord, mapRun_remaining_assoc] using h
  · intro Z a e w h
    have h' : (a ≫ mapRun L M f hf) ≫ remainingWord L M = L.consEntry e w := by
      simpa [remainingWord, mapRun_remaining_assoc] using h
    rw [← Category.assoc, advance_cons L M A a e w h, ← Category.assoc, advance_cons L M B _ e w h']
    apply pullback.hom_ext
    · change (_ ≫ mapRun L M f hf) ≫ remaining L M = _ ≫ remaining L M
      simp only [Category.assoc, mapRun_remaining, advanceCons, make_remaining]
    · change (_ ≫ mapRun L M f hf) ≫ value L M = _ ≫ value L M
      simp only [Category.assoc, mapRun_value, advanceCons, make_value, make_value_assoc]
      exact (ha e (a ≫ value L M) _).trans (by congr 1; simp)

theorem actPath_map
    (ha : ∀ {Z : D} (e : Z ⟶ E) (i : Z ⟶ I) (h : e ≫ s = i ≫ ρ),
      A.applyEdge e i h ≫ f = B.applyEdge e (i ≫ f) (by simpa [hf] using h)) :
    actPath L M A ≫ f = mapRun L M f hf ≫ actPath L M B := by
  rw [actPath, Category.assoc]
  have he := L.iterate_natural (advance L M A) (advance L M B) (mapRun L M f hf)
    (mapRun_advance L M A B f hf ha) (𝟙 _) (remainingWord L M)
  have hw : mapRun L M f hf ≫ remainingWord L M (s := s) (t := t) = remainingWord L M := by
    simp [remainingWord, mapRun_remaining_assoc]
  rw [← mapRun_value L M f hf, ← Category.assoc, comp_actPath, finish, finish, Category.id_comp,
    he, Category.id_comp, hw]

theorem evaluate_map
    (ha : ∀ {Z : D} (e : Z ⟶ E) (i : Z ⟶ I) (h : e ≫ s = i ≫ ρ),
      A.applyEdge e i h ≫ f = B.applyEdge e (i ≫ f) (by simpa [hf] using h))
    (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ source L M s t = i ≫ ρ) :
    evaluate L M A p i h ≫ f = evaluate L M B p (i ≫ f) (by simpa [hf] using h) := by
  rw [evaluate, Category.assoc, actPath_map L M A B f hf ha, ← Category.assoc, evaluate]
  congr 1
  apply pullback.hom_ext <;> simp [mapRun, makeRun, remaining, value]

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths.Action
