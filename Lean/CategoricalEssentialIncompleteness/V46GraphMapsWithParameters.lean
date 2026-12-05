module

public import CategoricalEssentialIncompleteness.V46ParameterizedGraphPaths
public import CategoricalEssentialIncompleteness.V46ComposedPathActions

/-! # A morphism of graphs with a parameter preserves path composition

The word of the image path is obtained by mapping all of its edges at the
same parameter. This operation preserves identity paths, individual edges,
composition, and the remainder after the first edge.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V E' V' P U : D} {s t : E ⟶ V} {s' t' : E' ⟶ V'}

structure GraphMap (P : D) (s t : E ⟶ V) (s' t' : E' ⟶ V') where
  edge : P ⨯ E ⟶ E'
  vertex : P ⨯ V ⟶ V'
  source : edge ≫ s' = prod.map (𝟙 P) s ≫ vertex
  target : edge ≫ t' = prod.map (𝟙 P) t ≫ vertex

namespace GraphMap
variable (G : GraphMap P s t s' t')
def edgeAt (x : U ⟶ P) (e : U ⟶ E) := prod.lift x e ≫ G.edge
def vertexAt (x : U ⟶ P) (v : U ⟶ V) := prod.lift x v ≫ G.vertex

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem edgeAt_source (x : U ⟶ P) (e : U ⟶ E) : G.edgeAt x e ≫ s' = G.vertexAt x (e ≫ s) := by
  simp [edgeAt, vertexAt, G.source, prod.lift_map_assoc]

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem edgeAt_target (x : U ⟶ P) (e : U ⟶ E) : G.edgeAt x e ≫ t' = G.vertexAt x (e ≫ t) := by
  simp [edgeAt, vertexAt, G.target, prod.lift_map_assoc]

variable (L : StableListAlgebra E) (M : StableListAlgebra V) (L' : StableListAlgebra E') (M' : StableListAlgebra V')

def image (x : U ⟶ P) (p : U ⟶ paths L M s t) :=
  mapAt L M L' M' G.edge G.vertex G.source G.target x p

@[simp, reassoc] theorem image_source (x : U ⟶ P) (p : U ⟶ paths L M s t) :
    G.image L M L' M' x p ≫ InternalGraphPaths.source L' M' s' t' = G.vertexAt x (p ≫ InternalGraphPaths.source L M s t) := by
  simp [image, mapAt, vertexAt, InternalGraphPaths.source, lift_endpoints_assoc]

@[simp, reassoc] theorem image_target (x : U ⟶ P) (p : U ⟶ paths L M s t) :
    G.image L M L' M' x p ≫ InternalGraphPaths.target L' M' s' t' = G.vertexAt x (p ≫ InternalGraphPaths.target L M s t) := by
  simp [image, mapAt, vertexAt, InternalGraphPaths.target, lift_endpoints_assoc]

@[simp, reassoc] theorem image_word (x : U ⟶ P) (p : U ⟶ paths L M s t) :
    G.image L M L' M' x p ≫ word L' M' s' t' = L.mapAt L' G.edge x (p ≫ word L M s t) := by
  simp [image, mapAt]

@[simp] theorem comp_image {Z : D} (k : Z ⟶ U) (x : U ⟶ P) (p : U ⟶ paths L M s t) :
    k ≫ G.image L M L' M' x p = G.image L M L' M' (k ≫ x) (k ≫ p) := by
  apply hom_ext L' M' s' t' <;> simp [vertexAt, prod.comp_lift_assoc]

@[simp] theorem image_identity (x : U ⟶ P) (v : U ⟶ V) :
    G.image L M L' M' x (v ≫ identityPath L M s t) = G.vertexAt x v ≫ identityPath L' M' s' t' := by
  apply hom_ext L' M' s' t' <;> simp [StableListAlgebra.emptyWord]
  exact L.mapAt_empty L' G.edge x

@[simp] theorem image_edge (x : U ⟶ P) (e : U ⟶ E) :
    G.image L M L' M' x (e ≫ edgePath L M s t) = G.edgeAt x e ≫ edgePath L' M' s' t' := by
  apply hom_ext L' M' s' t'
  · simp
  · simp
  · simp [edgeAt]

theorem image_compose (x : U ⟶ P) (p q : U ⟶ paths L M s t)
    (h : p ≫ InternalGraphPaths.target L M s t = q ≫ InternalGraphPaths.source L M s t) :
    G.image L M L' M' x (compose L M s t p q h) =
    compose L' M' s' t' (G.image L M L' M' x p) (G.image L M L' M' x q) (by simp [h]) := by
  apply hom_ext L' M' s' t' <;> simp [StableListAlgebra.mapAt_concat]

theorem image_remainder (x : U ⟶ P) (p : U ⟶ paths L M s t) (e : U ⟶ E) (w)
    (h : p ≫ word L M s t = L.consEntry e w) :
    G.image L M L' M' x (remainder L M s t p e w h) =
    remainder L' M' s' t' (G.image L M L' M' x p) (G.edgeAt x e) (L.mapAt L' G.edge x w)
      (by simp [h, edgeAt]) := by
  apply hom_ext L' M' s' t' <;> simp

end GraphMap
end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
