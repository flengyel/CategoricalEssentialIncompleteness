module

public import CategoricalEssentialIncompleteness.V46RulePremisePathComparison

/-! # Commutation of every proof constructor with the path comparison -/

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
local notation "T" => derivations L R
local notation "T'" => derivations M (S)

@[reassoc] theorem ruleEdge_square (i : Fin (N+1)) (r : U ⟶ R.instances i) (v : U ⟶ stack (F := F) L) :
    K.map (ruleEdge L R i r v) ≫ (edgesIso h R).hom = ruleEdge M (S) i (K.map r) (K.map v ≫ (stackIso h F).hom) := by
  unfold ruleEdge
  rw [K.map_comp, Category.assoc, edgesIso_injection, ← Category.assoc]
  apply congrArg (· ≫ _)
  apply prod.hom_ext
  · rw [Category.assoc, edgeIso_rule, ← K.map_comp, prod.lift_fst, prod.lift_fst]
  · rw [Category.assoc, edgeIso_stack, ← K.map_comp_assoc, prod.lift_snd, prod.lift_snd]

@[reassoc] theorem rulePath_square (i : Fin (N+1)) :
    K.map (rulePath L R i) ≫ (proofIso h R).hom = ruleInput h R i ≫ rulePath M (S) i := by
  apply pullback.hom_ext
  · change (K.map (rulePath L R i) ≫ (proofIso h R).hom) ≫ proofPath M (S) =
      (ruleInput h R i ≫ rulePath M (S) i) ≫ proofPath M (S)
    rw [Category.assoc, proofIso_path, ← K.map_comp_assoc, rulePath_path, (G).mapCompose]
    obtain ⟨_, he⟩ := rulePath_decomposes M (S) i (ruleInput h R i)
    rw [he]
    apply InternalGraphPaths.compose_congr
    · rw [arguments, premisePaths_path, ruleInput_premises]
    · rw [K.map_comp, Category.assoc, (G).mapEdge, ← Category.assoc]
      apply congrArg (· ≫ _)
      unfold lastEdge
      refine (ruleEdge_square h R i _ _).trans ?_
      rw [ruleInput_instance]
      exact congrArg (ruleEdge M (S) i _) ((h.compare F).map_empty (U := R.ruleObject (T) i))
  · change (K.map (rulePath L R i) ≫ (proofIso h R).hom) ≫ (T').hom =
      (ruleInput h R i ≫ rulePath M (S) i) ≫ (T').hom
    rw [Category.assoc, proofIso_conclusion, ← K.map_comp, rulePath_conclusion, Category.assoc, rulePath_conclusion]
    change K.map (pullback.fst _ _ ≫ R.conclusion i) = ruleInput h R i ≫ pullback.fst _ _ ≫ K.map (R.conclusion i)
    rw [K.map_comp, ruleInput_instance_assoc]

def algebraIso : FiniteInferenceEvaluation.algebra K R (algebra L R) ≅ algebra M (S) :=
  Endofunctor.Algebra.isoMk (proofFamilyIso h R) (by
    apply Over.OverMorphism.ext
    change (Limits.Sigma.map ((S).ruleMap (proofFamilyIso h R).hom)) ≫ Sigma.desc (rulePath M (S)) =
      ((FiniteInferenceEvaluation.sumIso K R (T)).inv ≫ K.map (Sigma.desc (rulePath L R))) ≫ (proofIso h R).hom
    apply (cancel_epi (FiniteInferenceEvaluation.sumIso K R (T)).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    apply FiniteInferenceEvaluation.mapSum_hom_ext K (R.ruleObject (T))
    intro i
    rw [FiniteInferenceEvaluation.sumIso_iota_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc,
      ← K.map_comp_assoc, Sigma.ι_comp_desc, rulePath_square, ruleInput, Category.assoc])

end CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
