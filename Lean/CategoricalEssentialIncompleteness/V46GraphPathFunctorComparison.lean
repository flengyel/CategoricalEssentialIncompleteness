module

public import CategoricalEssentialIncompleteness.V46ListParameterMapComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Preservation of the path object of an internal graph

A finite-limit-preserving functor that preserves the edge and vertex
list algebras carries the composability equalizer to the one for the
image graph. Its comparison respects both endpoints and the edge word.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
namespace InternalGraphPaths
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable (K : C ⥤ D) [PreservesFiniteLimits K]
variable {E V : C} {E' V' : D}

structure FunctorComparison (L : StableListAlgebra E) (M : StableListAlgebra V)
    (L' : StableListAlgebra E') (M' : StableListAlgebra V') (s t : E ⟶ V) (s' t' : E' ⟶ V') where
  edge : K.obj E ≅ E'
  vertex : K.obj V ≅ V'
  edges : ListAlgebra.FunctorComparison K edge L.algebra L'.algebra
  vertices : ListAlgebra.FunctorComparison K vertex M.algebra M'.algebra
  source : K.map s ≫ vertex.hom = edge.hom ≫ s'
  target : K.map t ≫ vertex.hom = edge.hom ≫ t'

namespace FunctorComparison
variable {K} {L : StableListAlgebra E} {M : StableListAlgebra V} {L' : StableListAlgebra E'} {M' : StableListAlgebra V'}
variable {s t : E ⟶ V} {s' t' : E' ⟶ V'} (G : FunctorComparison K L M L' M' s t s' t')

def candidateIso : K.obj (candidate (V := V) L) ≅ candidate (V := V') L' :=
  asIso (prodComparison K _ _) ≪≫ prod.mapIso
    (asIso (prodComparison K V V) ≪≫ prod.mapIso G.vertex G.vertex) G.edges.words

@[reassoc] theorem candidate_source : G.candidateIso.hom ≫ prod.fst ≫ prod.fst =
    K.map ((prod.fst : candidate (V := V) L ⟶ _) ≫ prod.fst) ≫ G.vertex.hom := by
  simp [candidateIso, K.map_comp]
@[reassoc] theorem candidate_target : G.candidateIso.hom ≫ prod.fst ≫ prod.snd =
    K.map ((prod.fst : candidate (V := V) L ⟶ _) ≫ prod.snd) ≫ G.vertex.hom := by
  simp [candidateIso, K.map_comp]
@[reassoc] theorem candidate_word : G.candidateIso.hom ≫ prod.snd = K.map prod.snd ≫ G.edges.words.hom := by
  simp [candidateIso]

private theorem mappedConcat {U : C} (w v : U ⟶ M.algebra.carrier) :
    K.map (M.concat w v) ≫ G.vertices.words.hom = M'.concat (K.map w ≫ G.vertices.words.hom) (K.map v ≫ G.vertices.words.hom) := by
  have h := ListAlgebra.FunctorComparison.map_concat_at K M (𝟙 (K.obj U)) w v
  simp only [Category.id_comp] at h
  rw [h, G.vertices.concat]

theorem sources_square : K.map (sources L M s) ≫ G.vertices.words.hom = G.candidateIso.hom ≫ sources L' M' s' := by
  simp only [sources, ← Category.assoc]
  rw [Category.assoc G.candidateIso.hom]
  change K.map (M.concat (prod.snd ≫ L.mapEntries M s) ((prod.fst ≫ prod.snd) ≫ M.singleton)) ≫ G.vertices.words.hom =
    G.candidateIso.hom ≫ M'.concat (prod.snd ≫ L'.mapEntries M' s') ((prod.fst ≫ prod.snd) ≫ M'.singleton)
  rw [G.mappedConcat, StableListAlgebra.comp_concat]
  apply congrArg₂ M'.concat
  · rw [K.map_comp, Category.assoc, G.edges.entries G.vertices s s' G.source, ← Category.assoc, ← G.candidate_word, Category.assoc]
  · rw [K.map_comp, Category.assoc, G.vertices.singleton, ← Category.assoc, ← G.candidate_target, Category.assoc, Category.assoc]

theorem targets_square : K.map (targets L M t) ≫ G.vertices.words.hom = G.candidateIso.hom ≫ targets L' M' t' := by
  change K.map (M.consEntry (prod.fst ≫ prod.fst) (prod.snd ≫ L.mapEntries M t)) ≫ G.vertices.words.hom =
    G.candidateIso.hom ≫ M'.consEntry (prod.fst ≫ prod.fst) (prod.snd ≫ L'.mapEntries M' t')
  refine (G.vertices.map_cons (prod.fst ≫ prod.fst) (prod.snd ≫ L.mapEntries M t)).trans ?_
  rw [StableListAlgebra.comp_consEntry]
  change M'.consEntry _ _ = _
  apply congrArg₂ M'.consEntry
  · exact G.candidate_source.symm
  · rw [K.map_comp, Category.assoc, G.edges.entries G.vertices t t' G.target, ← Category.assoc, ← G.candidate_word, Category.assoc]

def diagramIso := parallelPairIso (K.map (sources L M s)) (K.map (targets L M t)) (sources L' M' s') (targets L' M' t')
  G.candidateIso G.vertices.words G.sources_square G.targets_square

def pathsIso : K.obj (paths L M s t) ≅ paths L' M' s' t' :=
  PreservesEqualizer.iso K (sources L M s) (targets L M t) ≪≫ HasLimit.isoOfNatIso G.diagramIso

@[reassoc] theorem pathsIso_inclusion : G.pathsIso.hom ≫ equalizer.ι (sources L' M' s') (targets L' M' t') =
    K.map (equalizer.ι (sources L M s) (targets L M t)) ≫ G.candidateIso.hom := by
  change ((PreservesEqualizer.iso K _ _).hom ≫ (HasLimit.isoOfNatIso G.diagramIso).hom) ≫ limit.π _ WalkingParallelPair.zero = _
  rw [Category.assoc, HasLimit.isoOfNatIso_hom_π, ← Category.assoc]
  change ((PreservesEqualizer.iso K _ _).hom ≫ equalizer.ι _ _) ≫ G.candidateIso.hom = _
  simp

@[reassoc] theorem pathsIso_source : G.pathsIso.hom ≫ InternalGraphPaths.source L' M' s' t' =
    K.map (InternalGraphPaths.source L M s t) ≫ G.vertex.hom := by
  simp only [InternalGraphPaths.source, endpoints, Category.assoc, pathsIso_inclusion_assoc, candidate_source, K.map_comp]
@[reassoc] theorem pathsIso_target : G.pathsIso.hom ≫ InternalGraphPaths.target L' M' s' t' =
    K.map (InternalGraphPaths.target L M s t) ≫ G.vertex.hom := by
  simp only [InternalGraphPaths.target, endpoints, Category.assoc, pathsIso_inclusion_assoc, candidate_target, K.map_comp]
@[reassoc] theorem pathsIso_word : G.pathsIso.hom ≫ word L' M' s' t' = K.map (word L M s t) ≫ G.edges.words.hom := by
  simp only [word, pathsIso_inclusion_assoc, candidate_word, K.map_comp, Category.assoc]

end FunctorComparison
end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
