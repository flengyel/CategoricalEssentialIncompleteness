module

public import CategoricalEssentialIncompleteness.V46ProofListRulePaths

/-! # Evaluation in the algebra of derivation paths

Composing a list of proofs commutes with every inference edge. The path
action therefore gives this equation for arbitrary paths. Evaluating a
derivation on the empty input and composing its singleton result returns
the original derivation.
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
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N) {U : D}
local notation "B" => algebra lists R
local notation "T" => derivations lists R
local notation "L" => lists (Over.left (derivations lists R))
local notation "Lₑ" => lists (∐ (edge lists R))
local notation "M" => lists (stack (F := F) lists)
local notation "C" => compositionAction (Lₑ) (M) (source lists R) (target lists R)

def composingInput (a : U ⟶ inputs lists R B) :
    U ⟶ pullback (source lists R) (pathTarget lists R) :=
  pullback.lift (a ≫ pullback.fst _ _) ((a ≫ pullback.snd _ _) ≫ composedProofPath lists R)
    (by rw [Category.assoc, Category.assoc, composedProofPath_target, pullback.condition, Category.assoc])

theorem comp_composingInput {Z : D} (z : Z ⟶ U) (a : U ⟶ inputs lists R B) :
    z ≫ composingInput lists R a = composingInput lists R (z ≫ a) := by
  apply pullback.hom_ext <;> simp [composingInput]

theorem composingInput_action (a : U ⟶ inputs lists R B) :
    composingInput lists R a ≫ (C).act =
    compose _ _ _ _ ((a ≫ pullback.snd _ _) ≫ composedProofPath lists R) ((a ≫ pullback.fst _ _) ≫ edgePath _ _ _ _)
      (by
        calc
          _ = (a ≫ pullback.snd _ _) ≫ labels lists R B := (Category.assoc _ _ _).trans
            (congrArg ((a ≫ pullback.snd _ _) ≫ ·) (composedProofPath_target lists R))
          _ = (a ≫ pullback.fst _ _) ≫ source lists R := by simp only [Category.assoc, pullback.condition]
          _ = _ := by simp only [Category.assoc, edge_source]) :=
  compositionAction_apply _ _ _ _ _ _ _

theorem composedProofPath_action :
    (action lists R B).act ≫ composedProofPath lists R =
    composingInput lists R (𝟙 _) ≫ (C).act := by
  apply inputs_ext lists R B
  intro i Z x v
  let a := labeledInput lists R B i x v
  rw [← Category.assoc (ruleInput lists R B i x v) (inputInclusion lists R B i),
    ← Category.assoc (ruleInput lists R B i x v) (inputInclusion lists R B i)]
  change a ≫ (action lists R B).act ≫ composedProofPath lists R = a ≫ composingInput lists R (𝟙 _) ≫ (C).act
  rw [← Category.assoc a (composingInput lists R (𝟙 _)), comp_composingInput, Category.comp_id, composingInput_action,
    ← Category.assoc a (action lists R B).act, labeledInput_act]
  obtain ⟨_,hh⟩ := composeProofs_rule lists R i x v
  apply hh.trans
  apply compose_congr (Lₑ) (M)
  · exact congrArg (· ≫ composedProofPath lists R) (labeledInput_word lists R B i x v).symm
  · exact congrArg (· ≫ edgePath _ _ _ _) (labeledInput_edge lists R B i x v).symm

theorem applyEdge_composedProofPath (e : U ⟶ ∐ (edge lists R)) (v : U ⟶ (L).algebra.carrier)
    (h : e ≫ source lists R = v ≫ labels lists R B) :
    (action lists R B).applyEdge e v h ≫ composedProofPath lists R =
    (C).applyEdge e (v ≫ composedProofPath lists R) (by rw [Category.assoc, composedProofPath_target]; exact h) := by
  unfold Action.applyEdge
  rw [Category.assoc, composedProofPath_action, ← Category.assoc, comp_composingInput, Category.comp_id]
  congr 1
  apply pullback.hom_ext <;> simp [composingInput]

theorem evaluate_composedProofPath (p : U ⟶ path lists R) (w : U ⟶ (L).algebra.carrier)
    (h : p ≫ pathSource lists R = w ≫ labels lists R B) :
    actOn lists R B p w h ≫ composedProofPath lists R =
    compose _ _ _ _ (w ≫ composedProofPath lists R) p (by rw [Category.assoc, composedProofPath_target]; exact h.symm) := by
  apply (Action.evaluate_map (Lₑ) (M) (action lists R B) (C) (composedProofPath lists R)
    (composedProofPath_target lists R) (applyEdge_composedProofPath lists R) p w h).trans
  exact evaluate_compositionAction (Lₑ) (M) (source lists R) (target lists R) _ _ _

theorem evalProof_self : evalProof lists R B = 𝟙 (T).left := by
  have h₀ : proofPath lists R ≫ pathSource lists R = (L).emptyWord (T).left ≫ labels lists R B := by
    exact (proofPath_source lists R).trans ((L).empty_mapEntries (lists F) (T).hom).symm
  have hh := evaluate_composedProofPath lists R (proofPath lists R) ((L).emptyWord _) h₀
  have lhs : actOn lists R B (proofPath lists R) ((L).emptyWord _) h₀ = evalProof lists R B ≫ (L).singleton :=
    resultWord_singleton lists R B
  have hid : (L).emptyWord (T).left ≫ composedProofPath lists R = (lists F).emptyWord _ ≫ identityPath _ _ _ _ := by
    rw [composedProofPath, ← Category.assoc, composeProofs_nil, emptyPath_path]
  have he : evalProof lists R B ≫ proofPath lists R = proofPath lists R := by
    have ho : (evalProof lists R B ≫ (L).singleton) ≫ composedProofPath lists R = evalProof lists R B ≫ proofPath lists R := by
      rw [composedProofPath, ← Category.assoc, composeProofs_singleton, proofFromEmpty_path]
    rw [lhs, ho] at hh
    apply hh.trans
    apply hom_ext (Lₑ) (M) (source lists R) (target lists R)
    · rw [compose_source, hid]
      simp [proofPath_source]
    · rw [compose_target]
    · rw [compose_word, hid, Category.assoc, identity_word, StableListAlgebra.comp_emptyWord, StableListAlgebra.empty_concat]
  apply pullback.hom_ext
  · change evalProof lists R B ≫ proofPath lists R = 𝟙 _ ≫ proofPath lists R
    simpa only [Category.id_comp] using he
  · change evalProof lists R B ≫ (T).hom = 𝟙 _ ≫ (T).hom
    rw [Category.id_comp]
    exact evalProof_conclusion lists R B

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
