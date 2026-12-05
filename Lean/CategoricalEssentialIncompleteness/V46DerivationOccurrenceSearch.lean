/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceRules
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceCriteria

/-! # The root conclusion searched in PA

The last assigned entry supplies the root value. The output program on
the decoded label determines that value uniquely in every model of PA. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open FailureOfComposition.CodedObjectMembership
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
variable {N : ℕ} (c : Fin (N+1) → 𝚺₁.Semisentence 1) (u v : Fin (N+1) → ℕ)

def treePredicate : 𝚺₁.Semisentence 1 := certificate N (record c u v)

def rootGraph : Relation := let P := treePredicate c u v; let V := output v
  .mkSigma “d z. !P.val d ∧ !V.val d z”

def rootIndex : ℕ := SyntacticSearch.searchIndex (rootGraph c u v)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[simp] theorem rootGraph_eval (d z : M) :
    (rootGraph c u v).val.Evalb ![d,z] ↔ (treePredicate c u v).val.Evalb ![d] ∧ (output v).val.Evalb ![d,z] := by
  simp [rootGraph]

theorem root_exists {d : M} (hd : (treePredicate c u v).val.Evalb ![d]) :
    ∃ z : M,(output v).val.Evalb ![d,z] := by
  obtain ⟨i,r,x,rfl⟩ := occurrence_cases N ((certificate_eval _ _ _).mp hd).1
  obtain ⟨z,hz⟩ := ((certificate_node _ (Nat.le_of_lt_succ i.isLt) r x).mp hd).2
  exact ⟨z,(output_node v i r x z).mpr ((record_node c u v i r x z).mp hz).2.1⟩

theorem rootIndex_uniform :
    Uniform 𝗣𝗔 (eventualGraph (rootIndex c u v)) (rootGraph c u v) := by
  apply SyntacticSearch.search_uniform_of_functional
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro d a b ha hb
  exact output_functional v d a b ((rootGraph_eval _ _ _ _ _).mp ha).2 ((rootGraph_eval _ _ _ _ _).mp hb).2

theorem rootIndex_domain_PA :
    𝗣𝗔 ⊢ “∀ d, !(treePredicate c u v).val d ↔ ∃ z, !(eventualGraph (rootIndex c u v)).val d z” := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  suffices ∀ d : M,(treePredicate c u v).val.Evalb ![d] ↔ ∃ z : M,(eventualGraph (rootIndex c u v)).val.Evalb ![d,z] by
    simpa using this
  intro d
  simp only [SyntacticModel.uniform_model 𝗣𝗔 M (rootIndex_uniform c u v),rootGraph_eval]
  exact ⟨fun hd => (root_exists c u v hd).imp (fun _ h => ⟨hd,h⟩),fun ⟨_,h,_⟩ => h⟩

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
