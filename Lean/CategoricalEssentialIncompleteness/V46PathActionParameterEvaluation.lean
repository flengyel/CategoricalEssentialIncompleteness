module

public import CategoricalEssentialIncompleteness.V46GraphActionParameters

/-! # Naturality of path evaluation under a parameterized action morphism -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
open Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V E' V' I I' P U : D} {s t : E ⟶ V} {s' t' : E' ⟶ V'} {ρ : I ⟶ V} {σ : I' ⟶ V'}
variable (L : StableListAlgebra E) (M : StableListAlgebra V) (L' : StableListAlgebra E') (M' : StableListAlgebra V')
variable {G : GraphMap P s t s' t'} (K : ActionMap G ρ σ)
variable (A : Action s t ρ) (B : Action s' t' σ)

@[reassoc] theorem Action.advance_actPath : advance L M A ≫ actPath L M A = actPath L M A := by
  apply L.eq_of_casesOver (remainingWord L M)
  · intro Z a ha
    rw [← Category.assoc, advance_empty _ _ _ _ ha]
  · intro Z a e w ha
    rw [← Category.assoc, advance_cons _ _ _ _ _ _ ha]
    exact (actPath_cons L M A a e w ha).symm

namespace ActionMap
theorem actPath_natural (hs : K.PreservesSteps A B) :
    K.stateAt prod.fst (prod.snd ≫ actPath L M A) =
      K.imageRun L M L' M' prod.fst prod.snd ≫ actPath L' M' B := by
  let d := prod.map (𝟙 P) (advance L M A)
  let w : P ⨯ Run L M (s := s) (t := t) ρ ⟶ L.algebra.carrier := prod.snd ≫ remainingWord L M
  have hd : d ≫ w = w ≫ L.tail := by simp [d, w, advance_word, prod.map_snd_assoc]
  apply L.bounded_induction d w hd
  · simp [d, prod.map_snd_assoc, advance_actPath]
  · rw [← Category.assoc, imageRun_advance L M L' M' K A B hs, Category.assoc, advance_actPath]
  · intro Z a ha
    have hw : (a ≫ prod.snd) ≫ remainingWord L M = L.emptyWord Z := (Category.assoc _ _ _).trans ha
    have hw' : K.imageRun L M L' M' (a ≫ prod.fst) (a ≫ prod.snd) ≫ remainingWord L' M' = L'.emptyWord Z := by
      rw [imageRun_word, hw, StableListAlgebra.mapAt_empty]
    rw [comp_stateAt, ← Category.assoc, actPath_empty _ _ _ _ hw, ← Category.assoc, comp_imageRun,
      actPath_empty _ _ _ _ hw', imageRun_value]

theorem evaluate_natural (hs : K.PreservesSteps A B) (x : U ⟶ P) (p : U ⟶ paths L M s t) (i : U ⟶ I)
    (hp : p ≫ source L M s t = i ≫ ρ) :
    K.stateAt x (evaluate L M A p i hp) =
    evaluate L' M' B (G.image L M L' M' x p) (K.stateAt x i) (by simp [hp]) := by
  let a := makeRun L M p i hp
  have h := congrArg (prod.lift x a ≫ ·) (actPath_natural L M L' M' K A B hs)
  rw [comp_stateAt, prod.lift_fst, prod.lift_snd_assoc, ← Category.assoc, comp_imageRun, prod.lift_fst,
    prod.lift_snd] at h
  apply h.trans
  unfold imageRun
  change evaluate L' M' B _ _ _ = _
  apply evaluate_congr <;> simp [a]

end ActionMap
end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
