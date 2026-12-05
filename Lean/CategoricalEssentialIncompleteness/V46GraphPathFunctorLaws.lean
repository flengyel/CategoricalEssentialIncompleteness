module

public import CategoricalEssentialIncompleteness.V46GraphPathFunctorComparison
public import CategoricalEssentialIncompleteness.V46PathDecomposition

/-! # Identities, generating edges, and composition under the path comparison -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
namespace ListAlgebra.FunctorComparison
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable {K : C ⥤ D} [PreservesFiniteLimits K] {A A' P U : C} {B B' P' : D}
variable {a : K.obj A ≅ B} {b : K.obj A' ≅ B'} {L : StableListAlgebra A} {N : StableListAlgebra A'}
variable {M : StableListAlgebra B} {O : StableListAlgebra B'}
variable (c : FunctorComparison K a L.algebra M.algebra) (d : FunctorComparison K b N.algebra O.algebra)

@[reassoc] theorem mapConcat (w v : U ⟶ L.algebra.carrier) :
    K.map (L.concat w v) ≫ c.words.hom = M.concat (K.map w ≫ c.words.hom) (K.map v ≫ c.words.hom) := by
  have h := map_concat_at K L (𝟙 (K.obj U)) w v
  simp only [Category.id_comp] at h
  rw [h, c.concat]

@[reassoc] theorem mapWithParameter (p : K.obj P ≅ P') (f : P ⨯ A ⟶ A') (g : P' ⨯ B ⟶ B')
    (hf : K.map f ≫ b.hom = prodComparison K P A ≫ prod.map p.hom a.hom ≫ g) (x : U ⟶ P) (w : U ⟶ L.algebra.carrier) :
    K.map (L.mapAt N f x w) ≫ d.words.hom = M.mapAt O g (K.map x ≫ p.hom) (K.map w ≫ c.words.hom) := by
  have h := map_parameter_at K L N f (𝟙 (K.obj U)) x w
  simp only [Category.id_comp] at h
  rw [h, c.mapAt d p f g hf]

end ListAlgebra.FunctorComparison
namespace InternalGraphPaths.FunctorComparison
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable {K : C ⥤ D} [PreservesFiniteLimits K] {E V U : C} {E' V' : D}
variable {L : StableListAlgebra E} {M : StableListAlgebra V} {L' : StableListAlgebra E'} {M' : StableListAlgebra V'}
variable {s t : E ⟶ V} {s' t' : E' ⟶ V'} (G : FunctorComparison K L M L' M' s t s' t')

@[reassoc] theorem mapIdentity : K.map (identityPath L M s t) ≫ G.pathsIso.hom = G.vertex.hom ≫ identityPath L' M' s' t' := by
  apply hom_ext L' M' s' t'
  · simp only [Category.assoc, G.pathsIso_source, ← K.map_comp_assoc, identity_source, K.map_id, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, G.pathsIso_target, ← K.map_comp_assoc, identity_target, K.map_id, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, G.pathsIso_word, ← K.map_comp_assoc, identity_word, Category.assoc, identity_word]
    exact (G.edges.map_empty (U := V)).trans (L'.comp_emptyWord G.vertex.hom).symm

@[reassoc] theorem mapEdge : K.map (edgePath L M s t) ≫ G.pathsIso.hom = G.edge.hom ≫ edgePath L' M' s' t' := by
  apply hom_ext L' M' s' t'
  · simp only [Category.assoc, G.pathsIso_source, ← K.map_comp_assoc, edge_source, G.source]
  · simp only [Category.assoc, G.pathsIso_target, ← K.map_comp_assoc, edge_target, G.target]
  · simp only [Category.assoc, G.pathsIso_word, ← K.map_comp_assoc, edge_word, G.edges.singleton]

theorem mapCompose (p q : U ⟶ paths L M s t) (h : p ≫ InternalGraphPaths.target L M s t = q ≫ InternalGraphPaths.source L M s t) :
    K.map (compose L M s t p q h) ≫ G.pathsIso.hom = compose L' M' s' t' (K.map p ≫ G.pathsIso.hom) (K.map q ≫ G.pathsIso.hom)
      (by simp only [Category.assoc, G.pathsIso_source, G.pathsIso_target, ← K.map_comp_assoc, h]) := by
  apply hom_ext L' M' s' t'
  · simp only [Category.assoc, G.pathsIso_source, ← K.map_comp_assoc, compose_source]
  · simp only [Category.assoc, G.pathsIso_target, ← K.map_comp_assoc, compose_target]
  · simp only [Category.assoc, G.pathsIso_word, ← K.map_comp_assoc, compose_word, G.edges.mapConcat]

end InternalGraphPaths.FunctorComparison
end CategoricalEssentialIncompleteness.V46
