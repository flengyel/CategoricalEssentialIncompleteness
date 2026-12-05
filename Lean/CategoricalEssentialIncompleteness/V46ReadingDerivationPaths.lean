module
public import CategoricalEssentialIncompleteness.V46RecordingDerivationPaths

/-! # Reconstructing trees along paths of rule edges

Reading one edge replaces the ordered suffix with its parent. Recording all
trees on the resulting stack preserves every edge read so far, including
the lower stack in that edge. These two equations hold over arbitrary
parameters in the category. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleTreePaths
open InternalGraphPaths RuleStackPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable (B : Endofunctor.Algebra R.inference) (I : IsInitial B) {U : D}
local notation "L" => lists B.a.left

theorem read_edge (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) (w : U ⟶ (L).algebra.carrier) :
    (action lists R B).applyEdge (ruleEdge lists R i (x ≫ pullback.fst _ _) (w ≫ labels lists R B))
      ((L).withSuffix i w (x ≫ pullback.snd _ _)) (ruleInput_source lists R B i x w) =
      (L).concat w ((x ≫ operation R B i) ≫ (L).singleton) := ruleInput_action lists R B i x w

/-- Reading the entire tree starting at any lower stack appends that same tree. -/
theorem read_recordAt (w : U ⟶ (L).algebra.carrier) (d : U ⟶ B.a.left) :
    actOn lists R B (recordAt lists R B I (w ≫ labels lists R B) d) w (recordAt_source lists R B I _ _) =
      (L).concat w (d ≫ (L).singleton) := by
  let u := d ≫ (record lists R B I).f.left
  let path := u ≫ proofPath lists R
  have h : path ≫ pathSource lists R = (L).emptyWord U ≫ labels lists R B := by
    simp [path,proofPath_source,labels]
    exact (lists F).comp_emptyWord u
  have hp := evaluate_prefix lists R B w ((L).emptyWord U) path h
  apply Eq.trans _ (hp.trans _)
  · exact Action.evaluate_congr _ _ _ rfl ((L).concat_empty _).symm
  · apply congrArg ((L).concat w)
    apply (evaluate_proof lists R B u).trans
    apply congrArg (· ≫ (L).singleton)
    change (d ≫ (record lists R B I).f.left) ≫ (readPath lists R B).f.left = d
    rw [Category.assoc,record_read,Category.comp_id]

def recordStack : (L).algebra.carrier ⟶ path lists R :=
  mapValues lists R (record lists R B I) ≫ composedProofPath lists R

@[reassoc] theorem recordStack_target : recordStack lists R B I ≫ pathTarget lists R = labels lists R B := by
  rw [recordStack,Category.assoc,composedProofPath_target,mapValues_labels]

/-- The composite of the ordered paths for the new tree stack is the original
composite followed by the entire prefix just read. -/
theorem record_readPrefix (p : U ⟶ path lists R) (w : U ⟶ (L).algebra.carrier)
    (h : p ≫ pathSource lists R = w ≫ labels lists R B) :
    actOn lists R B p w h ≫ recordStack lists R B I =
      compose _ _ _ _ (w ≫ recordStack lists R B I) p (by rw [Category.assoc,recordStack_target]; exact h.symm) := by
  let f := record lists R B I
  let W := mapValues lists R f
  have hmap : actOn lists R B p w h ≫ W = actOn lists R (algebra lists R) p (w ≫ W) (by
      rw [Category.assoc,mapValues_labels]; exact h) :=
    Action.evaluate_map _ _ _ _ W (mapValues_labels lists R f) (applyEdge_map lists R f) p w h
  change _ ≫ W ≫ composedProofPath lists R = _
  rw [← Category.assoc,hmap]
  exact (evaluate_composedProofPath lists R p (w ≫ W) _).trans (compose_congr _ _ (Category.assoc _ _ _) rfl)

end CategoricalEssentialIncompleteness.V46.RuleTreePaths
