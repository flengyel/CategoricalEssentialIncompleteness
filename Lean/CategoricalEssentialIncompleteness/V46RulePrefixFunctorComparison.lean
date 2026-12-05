module

public import CategoricalEssentialIncompleteness.V46DerivationPathPullbacks

/-! # Prefixing stacks and proof paths commutes with reindexing -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
open RuleStackPaths FiniteRuleTransport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable {K : C ⥤ D} [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable {L : (X : C) → StableListAlgebra X} {M : (Y : D) → StableListAlgebra Y}
variable (h : PreservesListAlgebras K L M) {F U : C} {N : ℕ} (R : RulePresentation F N)
local notation "S" => mappedRules K R
local notation "G" => graph h R

omit [PreservesFiniteCoproducts K] in
theorem prefixStep_square (i : Fin (N+1)) :
    K.map (prefixStep L R i) ≫ (edgeIso h R i).hom =
      prodComparison K _ _ ≫ prod.map (stackIso h F).hom (edgeIso h R i).hom ≫ prefixStep M (S) i := by
  apply prod.hom_ext
  · rw [Category.assoc, edgeIso_rule, ← K.map_comp, prefixStep, prod.lift_fst]
    simp only [prefixStep, Category.assoc, prod.lift_fst, prod.map_snd_assoc, prodComparison_snd_assoc, edgeIso_rule, K.map_comp]
  · rw [Category.assoc, edgeIso_stack, ← K.map_comp_assoc]
    change K.map (prefixStep L R i ≫ prod.snd) ≫ (stackIso h F).hom = _
    rw [prefixStep, prod.lift_snd, (h.compare F).mapConcat]
    simp only [prefixStep, Category.assoc, prod.lift_snd, StableListAlgebra.comp_concat, prod.map_fst,
      prod.map_snd_assoc, prodComparison_fst_assoc, prodComparison_snd_assoc, edgeIso_stack, K.map_comp]

theorem prefixEdge_square :
    K.map (prefixEdge L R) ≫ (edgesIso h R).hom =
      prodComparison K _ _ ≫ prod.map (stackIso h F).hom (edgesIso h R).hom ≫ prefixEdge M (S) := by
  let := FiniteSorts.constant_preservesFiniteCoproducts (stack (F := F) L)
  apply FiniteInferenceEvaluation.mapSum_hom_ext (stackProduct (F := F) L ⋙ K) (edge L R)
  intro i
  change K.map (prod.map (𝟙 _) (Sigma.ι (edge L R) i)) ≫ K.map (prefixEdge L R) ≫ (edgesIso h R).hom = _
  rw [← K.map_comp_assoc, prefixEdge_injection, K.map_comp, Category.assoc, edgesIso_injection,
    ← Category.assoc, prefixStep_square]
  change _ = K.map (prod.map (𝟙 _) (Sigma.ι (edge L R) i)) ≫ prodComparison K _ _ ≫ _ ≫ _
  rw [prodComparison_natural_assoc, prod.map_map_assoc, K.map_id, Category.id_comp, edgesIso_injection]
  have he : prod.map (stackIso h F).hom ((edgeIso h R i).hom ≫ Sigma.ι (edge M (S)) i) =
      prod.map (stackIso h F).hom (edgeIso h R i).hom ≫ prod.map (𝟙 _) (Sigma.ι (edge M (S)) i) := by
    rw [prod.map_map, Category.comp_id]
  rw [he]
  simp only [Category.assoc, prefixEdge_injection]

@[reassoc] theorem prefixPath_word (v : U ⟶ stack (F := F) L) (p : U ⟶ path L R) :
    prefixPath L R v p ≫ InternalGraphPaths.word _ _ _ _ =
      (L (∐ edge L R)).mapAt (L (∐ edge L R)) (prefixEdge L R) v (p ≫ InternalGraphPaths.word _ _ _ _) := by
  simp [prefixPath, InternalGraphPaths.mapAt]

theorem mapPrefix (v : U ⟶ stack (F := F) L) (p : U ⟶ path L R) :
    K.map (prefixPath L R v p) ≫ (G).pathsIso.hom =
      prefixPath M (S) (K.map v ≫ (stackIso h F).hom) (K.map p ≫ (G).pathsIso.hom) := by
  apply InternalGraphPaths.hom_ext
  · rw [Category.assoc, (G).pathsIso_source, ← K.map_comp_assoc, prefixPath_source]
    refine ((h.compare F).mapConcat v (p ≫ pathSource L R)).trans ?_
    rw [prefixPath_source]
    simp only [K.map_comp, Category.assoc, (G).pathsIso_source]
    rfl
  · rw [Category.assoc, (G).pathsIso_target, ← K.map_comp_assoc, prefixPath_target]
    refine ((h.compare F).mapConcat v (p ≫ pathTarget L R)).trans ?_
    rw [prefixPath_target]
    simp only [K.map_comp, Category.assoc, (G).pathsIso_target]
    rfl
  · rw [Category.assoc, (G).pathsIso_word, ← K.map_comp_assoc, prefixPath_word, prefixPath_word]
    rw [(G).edges.mapWithParameter (G).edges (stackIso h F) (prefixEdge L R) (prefixEdge M (S)) (prefixEdge_square h R)]
    simp only [K.map_comp, Category.assoc, (G).pathsIso_word]

end CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
