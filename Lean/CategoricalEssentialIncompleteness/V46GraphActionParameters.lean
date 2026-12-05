module

public import CategoricalEssentialIncompleteness.V46GraphMapsWithParameters

/-! # Morphisms of graph actions with a parameter

A map on vertices, edges, and states that preserves a single action step
also preserves the iteration along any composable path.
-/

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

structure ActionMap (G : GraphMap P s t s' t') (ρ : I ⟶ V) (σ : I' ⟶ V') where
  state : P ⨯ I ⟶ I'
  over : state ≫ σ = prod.map (𝟙 P) ρ ≫ G.vertex

namespace ActionMap
variable {G : GraphMap P s t s' t'} (K : ActionMap G ρ σ)

def stateAt (x : U ⟶ P) (i : U ⟶ I) := prod.lift x i ≫ K.state

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem stateAt_over (x : U ⟶ P) (i : U ⟶ I) : K.stateAt x i ≫ σ = G.vertexAt x (i ≫ ρ) := by
  simp [stateAt, GraphMap.vertexAt, K.over, prod.lift_map_assoc]

omit [FinitaryExtensive D] in
@[simp] theorem comp_stateAt {Z : D} (k : Z ⟶ U) (x : U ⟶ P) (i : U ⟶ I) :
    k ≫ K.stateAt x i = K.stateAt (k ≫ x) (k ≫ i) := by simp [stateAt, prod.comp_lift_assoc]

def imageRun (x : U ⟶ P) (a : U ⟶ Run L M (s := s) (t := t) ρ) : U ⟶ Run L' M' (s := s') (t := t') σ :=
  makeRun L' M' (G.image L M L' M' x (a ≫ remaining L M)) (K.stateAt x (a ≫ value L M)) (by
    simp [remaining_source])

@[simp, reassoc] theorem imageRun_path (x : U ⟶ P) (a : U ⟶ Run L M (s := s) (t := t) ρ) :
    K.imageRun L M L' M' x a ≫ remaining L' M' = G.image L M L' M' x (a ≫ remaining L M) := make_remaining _ _ _ _ _

@[simp, reassoc] theorem imageRun_value (x : U ⟶ P) (a : U ⟶ Run L M (s := s) (t := t) ρ) :
    K.imageRun L M L' M' x a ≫ value L' M' = K.stateAt x (a ≫ value L M) := make_value _ _ _ _ _

@[simp, reassoc] theorem imageRun_word (x : U ⟶ P) (a : U ⟶ Run L M (s := s) (t := t) ρ) :
    K.imageRun L M L' M' x a ≫ remainingWord L' M' = L.mapAt L' G.edge x (a ≫ remainingWord L M) := by
  simp [remainingWord, imageRun_path_assoc]

@[simp] theorem comp_imageRun {Z : D} (k : Z ⟶ U) (x : U ⟶ P) (a : U ⟶ Run L M (s := s) (t := t) ρ) :
    k ≫ K.imageRun L M L' M' x a = K.imageRun L M L' M' (k ≫ x) (k ≫ a) := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ remaining L' M' = _ ≫ remaining L' M'
    simp
  · change (_ ≫ _) ≫ value L' M' = _ ≫ value L' M'
    simp

variable (A : Action s t ρ) (B : Action s' t' σ)

def PreservesSteps : Prop := ∀ {Z : D} (x : Z ⟶ P) (e : Z ⟶ E) (i : Z ⟶ I) (h : e ≫ s = i ≫ ρ),
  K.stateAt x (A.applyEdge e i h) = B.applyEdge (G.edgeAt x e) (K.stateAt x i) (by simp [h])

theorem imageRun_cons (hs : K.PreservesSteps A B) (x : U ⟶ P) (a : U ⟶ Run L M (s := s) (t := t) ρ)
    (e : U ⟶ E) (w) (hw : a ≫ remainingWord L M = L.consEntry e w) :
    K.imageRun L M L' M' x (advanceCons L M A a e w hw) =
    advanceCons L' M' B (K.imageRun L M L' M' x a) (G.edgeAt x e) (L.mapAt L' G.edge x w)
      (by rw [imageRun_word, hw, StableListAlgebra.mapAt_cons]; rfl) := by
  apply pullback.hom_ext
  · change _ ≫ remaining L' M' = _ ≫ remaining L' M'
    simp only [imageRun_path, advanceCons, make_remaining]
    rw [G.image_remainder]
  · change _ ≫ value L' M' = _ ≫ value L' M'
    simp only [imageRun_value, advanceCons, make_value]
    apply (hs x e (a ≫ value L M) _).trans
    congr 1

/-- Mapping the parameter and run takes the source computation step to the target step. -/
theorem imageRun_advance (hs : K.PreservesSteps A B) :
    prod.map (𝟙 P) (advance L M A) ≫ K.imageRun L M L' M' prod.fst prod.snd =
      K.imageRun L M L' M' prod.fst prod.snd ≫ advance L' M' B := by
  let W : P ⨯ Run L M (s := s) (t := t) ρ ⟶ L.algebra.carrier := prod.snd ≫ remainingWord L M
  apply L.eq_of_casesOver W
  · intro Z z h
    let x := z ≫ prod.fst
    let a := z ≫ prod.snd
    have he : a ≫ remainingWord L M = L.emptyWord Z := (Category.assoc _ _ _).trans h
    have hi : K.imageRun L M L' M' x a ≫ remainingWord L' M' = L'.emptyWord Z := by
      rw [imageRun_word, he, StableListAlgebra.mapAt_empty]
    simp only [comp_imageRun, prod.map_fst, prod.map_snd, Category.comp_id, ← Category.assoc]
    change K.imageRun L M L' M' x (a ≫ advance L M A) = K.imageRun L M L' M' x a ≫ advance L' M' B
    rw [advance_empty _ _ _ _ he, advance_empty _ _ _ _ hi]
  · intro Z z e w h
    let x := z ≫ prod.fst
    let a := z ≫ prod.snd
    have he : a ≫ remainingWord L M = L.consEntry e w := (Category.assoc _ _ _).trans h
    have hi : K.imageRun L M L' M' x a ≫ remainingWord L' M' = L'.consEntry (G.edgeAt x e) (L.mapAt L' G.edge x w) := by
      rw [imageRun_word, he, StableListAlgebra.mapAt_cons]
      rfl
    simp only [comp_imageRun, prod.map_fst, prod.map_snd, Category.comp_id, ← Category.assoc]
    change K.imageRun L M L' M' x (a ≫ advance L M A) = K.imageRun L M L' M' x a ≫ advance L' M' B
    rw [advance_cons _ _ _ _ _ _ he, advance_cons _ _ _ _ _ _ hi]
    exact imageRun_cons L M L' M' K A B hs x a e w he

end ActionMap
end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
