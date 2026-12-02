module

public import CategoricalEssentialIncompleteness.V46GraphPathFunctorLaws
public import CategoricalEssentialIncompleteness.V46NonemptyGraphPaths

/-! # Changing base in the two shifted lists defining nonempty paths -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths.FunctorComparison
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D] {K : C ⥤ D} [PreservesFiniteLimits K]
variable {E V : C} {E' V' : D} {L : StableListAlgebra E} {M : StableListAlgebra V}
variable {L' : StableListAlgebra E'} {M' : StableListAlgebra V'} {s t : E ⟶ V} {s' t' : E' ⟶ V'}
variable (G : FunctorComparison K L M L' M' s t s' t')

def nonemptyWordIso : K.obj (E ⨯ L.algebra.carrier) ≅ E' ⨯ L'.algebra.carrier :=
  asIso (prodComparison K _ _) ≪≫ prod.mapIso G.edge G.edges.words

def targetPairIso : K.obj (M.algebra.carrier ⨯ V) ≅ M'.algebra.carrier ⨯ V' :=
  asIso (prodComparison K _ _) ≪≫ prod.mapIso G.vertices.words G.vertex

@[reassoc] theorem nonemptyWord_head : G.nonemptyWordIso.hom ≫ prod.fst = K.map prod.fst ≫ G.edge.hom := by simp [nonemptyWordIso]
@[reassoc] theorem nonemptyWord_tail : G.nonemptyWordIso.hom ≫ prod.snd = K.map prod.snd ≫ G.edges.words.hom := by simp [nonemptyWordIso]
@[reassoc] theorem targetPair_prefix : G.targetPairIso.hom ≫ prod.fst = K.map prod.fst ≫ G.vertices.words.hom := by simp [targetPairIso]
@[reassoc] theorem targetPair_last : G.targetPairIso.hom ≫ prod.snd = K.map prod.snd ≫ G.vertex.hom := by simp [targetPairIso]

theorem mapSnoc : K.map M.snoc ≫ G.vertices.words.hom = G.targetPairIso.hom ≫ M'.snoc := by
  change K.map (M.concat prod.fst (prod.snd ≫ M.singleton)) ≫ _ = G.targetPairIso.hom ≫ M'.concat prod.fst (prod.snd ≫ M'.singleton)
  rw [G.vertices.mapConcat, M'.comp_concat, G.targetPair_prefix, G.targetPair_last_assoc, K.map_comp, Category.assoc, G.vertices.singleton]

theorem targetParts_square : K.map (targetParts L M t) ≫ G.targetPairIso.hom =
    G.nonemptyWordIso.hom ≫ targetParts L' M' t' := by
  apply M'.snoc_injective
  rw [Category.assoc, ← G.mapSnoc, ← K.map_comp_assoc, Category.assoc]
  have he := M.splitLast_snoc (prod.fst ≫ t) (prod.snd ≫ L.mapEntries M t)
  have he' := M'.splitLast_snoc (prod.fst ≫ t') (prod.snd ≫ L'.mapEntries M' t')
  change targetParts L M t ≫ M.snoc = _ at he
  change targetParts L' M' t' ≫ M'.snoc = _ at he'
  rw [he, he', M'.comp_consEntry]
  apply (G.vertices.map_cons (prod.fst ≫ t) (prod.snd ≫ L.mapEntries M t)).trans
  apply congrArg₂ M'.consEntry
  · rw [K.map_comp, Category.assoc, G.target, G.nonemptyWord_head_assoc]
  · rw [K.map_comp, Category.assoc, G.edges.entries G.vertices t t' G.target, G.nonemptyWord_tail_assoc]

theorem sourcesWithoutFirst_square : K.map (sourcesWithoutFirst L M s) ≫ G.vertices.words.hom =
    G.nonemptyWordIso.hom ≫ sourcesWithoutFirst L' M' s' := by
  simp only [sourcesWithoutFirst, K.map_comp, Category.assoc, G.edges.entries G.vertices s s' G.source, G.nonemptyWord_tail_assoc]

theorem targetsWithoutLast_square : K.map (targetsWithoutLast L M t) ≫ G.vertices.words.hom =
    G.nonemptyWordIso.hom ≫ targetsWithoutLast L' M' t' := by
  unfold targetsWithoutLast
  rw [K.map_comp, Category.assoc, ← G.targetPair_prefix, ← Category.assoc (K.map _) G.targetPairIso.hom prod.fst, G.targetParts_square, Category.assoc]

theorem lastTarget_square : K.map (lastTarget L M t) ≫ G.vertex.hom = G.nonemptyWordIso.hom ≫ lastTarget L' M' t' := by
  unfold lastTarget
  rw [K.map_comp, Category.assoc, ← G.targetPair_last, ← Category.assoc (K.map _) G.targetPairIso.hom prod.snd, G.targetParts_square, Category.assoc]

def nonemptyDiagramIso := parallelPairIso (K.map (targetsWithoutLast L M t)) (K.map (sourcesWithoutFirst L M s))
  (targetsWithoutLast L' M' t') (sourcesWithoutFirst L' M' s') G.nonemptyWordIso G.vertices.words
  G.targetsWithoutLast_square G.sourcesWithoutFirst_square

def nonemptyIso : K.obj (nonemptyPaths L M s t) ≅ nonemptyPaths L' M' s' t' :=
  PreservesEqualizer.iso K (targetsWithoutLast L M t) (sourcesWithoutFirst L M s) ≪≫ HasLimit.isoOfNatIso G.nonemptyDiagramIso

@[reassoc] theorem nonemptyIso_word : G.nonemptyIso.hom ≫ nonemptyWord L' M' s' t' =
    K.map (nonemptyWord L M s t) ≫ G.nonemptyWordIso.hom := by
  change ((PreservesEqualizer.iso K _ _).hom ≫ (HasLimit.isoOfNatIso G.nonemptyDiagramIso).hom) ≫ limit.π _ WalkingParallelPair.zero = _
  rw [Category.assoc, HasLimit.isoOfNatIso_hom_π, ← Category.assoc]
  change ((PreservesEqualizer.iso K _ _).hom ≫ equalizer.ι _ _) ≫ G.nonemptyWordIso.hom = _
  simp [nonemptyWord]

theorem mapNonempty : K.map (nonemptyPath L M s t) ≫ G.pathsIso.hom = G.nonemptyIso.hom ≫ nonemptyPath L' M' s' t' := by
  apply hom_ext L' M' s' t'
  · rw [Category.assoc, G.pathsIso_source, ← K.map_comp_assoc, nonempty_source]
    simp only [Category.assoc, nonempty_source, K.map_comp, G.nonemptyIso_word_assoc,
      G.nonemptyWord_head_assoc, G.source]
  · rw [Category.assoc, G.pathsIso_target, ← K.map_comp_assoc, nonempty_target]
    simp only [Category.assoc, nonempty_target, K.map_comp, G.nonemptyIso_word_assoc,
      G.lastTarget_square]
  · rw [Category.assoc, G.pathsIso_word, ← K.map_comp_assoc, nonempty_word]
    simp only [Category.assoc, nonempty_word, K.map_comp, G.nonemptyIso_word_assoc]
    exact congrArg (K.map (nonemptyWord L M s t) ≫ ·) (G.edges.cons.trans (Category.assoc ..).symm)

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths.FunctorComparison
