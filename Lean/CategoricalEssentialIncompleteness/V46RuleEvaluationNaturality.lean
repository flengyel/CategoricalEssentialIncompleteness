module

public import CategoricalEssentialIncompleteness.V46RuleStackActionMorphisms

/-! # Inference-algebra morphisms commute with proof evaluation

Applying an algebra morphism to every value in a stack preserves each
replacement of a finite suffix, hence the action along an entire path.
In particular it preserves the value obtained from a proof on the empty input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackPaths
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable {B C : Endofunctor.Algebra R.inference} (h : B ⟶ C) {U : D}

abbrev mapValues := (lists B.a.left).mapEntries (lists C.a.left) h.f.left

@[simp, reassoc] theorem mapValues_labels : mapValues lists R h ≫ labels lists R C = labels lists R B := by
  simp [mapValues, labels, StableListAlgebra.mapEntries_comp]

theorem operation_hom (i : Fin (N+1)) : operation R B i ≫ h.f.left = R.ruleMap h.f i ≫ operation R C i := by
  have hh := congrArg (fun f => Sigma.ι (R.ruleObject B.a) i ≫ f.left) h.h.symm
  simpa [operation, RulePresentation.inference] using hh

def mappedInput (a : U ⟶ inputs lists R B) : U ⟶ inputs lists R C :=
  pullback.lift (a ≫ pullback.fst _ _) ((a ≫ pullback.snd _ _) ≫ mapValues lists R h)
    (by simp [pullback.condition, mapValues_labels])

theorem mappedInput_act_rule (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) :
    labeledInput lists R B i x v ≫ (action lists R B).act ≫ mapValues lists R h =
    mappedInput lists R h (labeledInput lists R B i x v) ≫ (action lists R C).act := by
  let a := labeledInput lists R B i x v
  let u := v ≫ mapValues lists R h
  let y := x ≫ R.ruleMap h.f i
  have he : mappedInput lists R h a = labeledInput lists R C i y u := by
    apply pullback.hom_ext
    · simp [mappedInput, a, y, u, mapValues_labels]
    · simp only [mappedInput, pullback.lift_snd, a, labeledInput_word, y, u, Category.assoc, RulePresentation.ruleMap_snd]
      simpa only [Category.assoc] using (lists B.a.left).withSuffix_map (lists C.a.left) h.f.left i v (x ≫ pullback.snd _ _)
  rw [he, labeledInput_act, labeledInput_act_assoc]
  change _ ≫ (lists B.a.left).mapEntries (lists C.a.left) h.f.left = _
  rw [StableListAlgebra.concat_mapEntries]
  apply congrArg ((lists C.a.left).concat u)
  have hop : (x ≫ operation R B i) ≫ h.f.left = y ≫ operation R C i := by
    rw [Category.assoc, operation_hom, ← Category.assoc]
  calc
    _ = ((x ≫ operation R B i) ≫ h.f.left) ≫ (lists C.a.left).singleton := by
      simp only [Category.assoc, StableListAlgebra.singleton_mapEntries]
    _ = _ := congrArg (· ≫ (lists C.a.left).singleton) hop

theorem comp_mappedInput {Z : D} (k : Z ⟶ U) (a : U ⟶ inputs lists R B) :
    k ≫ mappedInput lists R h a = mappedInput lists R h (k ≫ a) := by
  apply pullback.hom_ext <;> simp [mappedInput]

theorem mapValues_action :
    (action lists R B).act ≫ mapValues lists R h = mappedInput lists R h (𝟙 _) ≫ (action lists R C).act := by
  apply inputs_ext lists R B
  intro i Z x v
  rw [← Category.assoc (ruleInput lists R B i x v) (inputInclusion lists R B i),
    ← Category.assoc (ruleInput lists R B i x v) (inputInclusion lists R B i)]
  change labeledInput lists R B i x v ≫ ((action lists R B).act ≫ _) =
    labeledInput lists R B i x v ≫ (mappedInput lists R h (𝟙 _) ≫ _)
  rw [← Category.assoc (labeledInput lists R B i x v) (mappedInput lists R h (𝟙 _)), comp_mappedInput, Category.comp_id]
  exact mappedInput_act_rule lists R h i x v

theorem applyEdge_map (e : U ⟶ ∐ (edge lists R)) (v : U ⟶ (lists B.a.left).algebra.carrier)
    (he : e ≫ source lists R = v ≫ labels lists R B) :
    (action lists R B).applyEdge e v he ≫ mapValues lists R h =
      (action lists R C).applyEdge e (v ≫ mapValues lists R h) (by simp [he]) := by
  unfold Action.applyEdge
  rw [Category.assoc, mapValues_action, ← Category.assoc, comp_mappedInput, Category.comp_id]
  congr 1
  apply pullback.hom_ext <;> simp [mappedInput]

theorem resultWord_map : resultWord lists R B ≫ mapValues lists R h = resultWord lists R C := by
  change Action.evaluate _ _ _ (proofPath lists R) ((lists B.a.left).emptyWord _) _ ≫ mapValues lists R h =
    Action.evaluate _ _ _ (proofPath lists R) ((lists C.a.left).emptyWord _) _
  rw [Action.evaluate_map _ _ _ _ (mapValues lists R h) (mapValues_labels lists R h) (applyEdge_map lists R h)]
  apply Action.evaluate_congr _ _ _ rfl
  exact (lists B.a.left).empty_mapEntries (lists C.a.left) h.f.left

theorem evalProof_map : evalProof lists R B ≫ h.f.left = evalProof lists R C := by
  apply (lists C.a.left).singleton_injective
  have he := resultWord_map lists R h
  rw [resultWord_singleton, resultWord_singleton] at he
  simpa [mapValues] using he

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
