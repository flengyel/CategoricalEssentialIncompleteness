/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46ArithmeticDiagonalSplitting
public import CategoricalEssentialIncompleteness.V46SyntacticExtension
public import FailureOfComposition.GodelGraph

/-! # Failure of reflection of standard separability in the PA syntactic category -/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates

namespace CategoricalEssentialIncompleteness.V46.StandardSeparability
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev guardExtension : ArithmeticTheory := insert (∼𝗣𝗔.consistent.val) 𝗣𝗔
instance : 𝗣𝗔 ⪯ guardExtension := Entailment.WeakerThan.ofSubset (Set.subset_insert _ _)
theorem guardExtension_consistent : Consistent guardExtension :=
  unprovable_iff_consistent_adjoin.mp (consistent_unprovable 𝗣𝗔)

/-- The unary predicate true at every input exactly when PA proves falsity. -/
def guard : Carrier := .mkSigma “x. ∃ p, !(ProofSearch.proofTarget 𝗣𝗔 ⊥).sigma p”

theorem guard_nat (n : ℕ) : ¬guard.val.Evalb ![n] := by
  simp [guard]
  intro p
  have hp := consequence_iff.mp (Theory.Proof.sound (numeral_nonproof_of_consistency 𝗣𝗔 p)) ℕ inferInstance
  simpa [models_iff, ProofSearch.notProofTarget, ProofSearch.proofTarget] using hp

theorem guard_ext (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* guardExtension] (x : M) :
    guard.val.Evalb ![x] := by
  have hPA : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := guardExtension) inferInstance
  have h := consequence_iff.mp (Theory.Proof.sound (proofBot_consistency_bridge 𝗣𝗔)) M hPA
  have hnot : M↓[ℒₒᵣ] ⊧ ∼𝗣𝗔.consistent.val := models_of_mem (T := guardExtension) (Set.mem_insert _ _)
  simp [models_iff] at h hnot
  simpa [guard] using not_forall.mp (fun hs => hnot (h.mp hs))

theorem standard_guard_zero :
    (SyntacticModel.modelRangeFunctor 𝗣𝗔 ℕ).mapIdem (predicateIdem 𝗣𝗔 guard) = ⊥ := by
  apply Idem.ext
  funext x
  apply Part.ext
  intro y
  change y ∈ (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map (predicateIdem 𝗣𝗔 guard).hom x ↔ _
  rw [ArithmeticDiagonalCodes.mem_model_relation]
  change SyntacticModel.programRelation 𝗣𝗔 ℕ (predicateClass 𝗣𝗔 guard) x y ↔ _
  simp [predicateClass_model, guard_nat]

/-- An extension of arithmetic theories keeps the program of a predicate unchanged. -/
theorem map_predicate (T U : ArithmeticTheory) [𝗣𝗔 ⪯ T] [𝗣𝗔 ⪯ U] [T ⪯ U]
    (C : Carrier) : (SyntacticExtension.rangeFunctor T U).mapIdem (predicateIdem T C) =
      predicateIdem U C := by
  apply Idem.ext
  apply CodedHom.ext
  rfl

theorem predicate_top (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] (C : Carrier)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x : M), C.val.Evalb ![x]) :
    predicateIdem T C = ⊤ := by
  apply Idem.ext
  apply CodedHom.ext
  apply programClass_ext T
  intro M _ _ x y
  change SyntacticModel.programRelation T M (predicateClass T C) x y ↔
    SyntacticModel.programRelation T M (objectIdempotent T .omega) x y
  rw [SyntacticModel.object_relation, predicateClass_model]
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  simp [h M x, FailureOfComposition.CodedObjectMembership.memberFormula_omega_eval]

theorem extension_guard_top :
    (SyntacticExtension.rangeFunctor 𝗣𝗔 guardExtension).mapIdem (predicateIdem 𝗣𝗔 guard) = ⊤ :=
  (map_predicate 𝗣𝗔 guardExtension guard).trans (predicate_top guardExtension guard guard_ext)

open ArithmeticDiagonalCodes
local notation "g" => predicateIdem 𝗣𝗔 guard
local notation "N" => SyntacticModel.modelRangeFunctor 𝗣𝗔 ℕ

/-- When the guard becomes the identity, a separator of the guarded pair
would give a separator of the quotient pair. -/
theorem guard_meet_inseparable (U : ArithmeticTheory) [𝗣𝗔 ⪯ U] (a b : Idem (omegaObject 𝗣𝗔))
    (hd : a ⊓ b = ⊥) (hg : (SyntacticExtension.rangeFunctor 𝗣𝗔 U).mapIdem g = ⊤)
    (hi : Inseparable ((SyntacticExtension.rangeFunctor 𝗣𝗔 U).mapIdem a)
      ((SyntacticExtension.rangeFunctor 𝗣𝗔 U).mapIdem b)) : Inseparable (g ⊓ a) (g ⊓ b) := by
  let F := SyntacticExtension.rangeFunctor 𝗣𝗔 U
  constructor
  · apply bot_unique
    calc
      (g ⊓ a) ⊓ (g ⊓ b) ≤ a ⊓ b := inf_le_inf inf_le_right inf_le_right
      _ = ⊥ := hd
  · rintro ⟨c, c', hc, h0, h1⟩
    have m0 := F.map_mono h0
    have m1 := F.map_mono h1
    rw [F.map_inf, hg, top_inf_eq] at m0 m1
    exact hi.no_separator ⟨_, _, F.map_complementary hc, m0, m1⟩

/-- A complementary separator would descend to a separator of the diagonal pair. -/
theorem guarded_inseparable : Inseparable (g ⊓ a0) (g ⊓ a1) :=
  guard_meet_inseparable guardExtension a0 a1 source_pair_inseparable.disjoint extension_guard_top
    (SyntacticExtension.extension_arbitrary_pair_inseparable_v46 𝗣𝗔 guardExtension
      guardExtension_consistent sourceTau sourceTau_isTuring
      (FailureOfComposition.TypedRecursionCategory.omegaCoprodIso 𝗣𝗔).symm)

/-- Both interpreted partial identities are empty. -/
theorem empty_image_inseparable : ∃ a b : Idem (omegaObject 𝗣𝗔),
    Inseparable a b ∧ (N).mapIdem a = ⊥ ∧ (N).mapIdem b = ⊥ := by
  refine ⟨g ⊓ a0, g ⊓ a1, guarded_inseparable, ?_, ?_⟩ <;>
    rw [(N).map_inf, standard_guard_zero, bot_inf_eq]

def conjunction (C D : Carrier) : Carrier := .mkSigma “x. !C.val x ∧ !D.val x”

theorem conjunction_eval {M : Type} [ORingStructure M] (C D : Carrier) (x : M) :
    (conjunction C D).val.Evalb ![x] ↔ C.val.Evalb ![x] ∧ D.val.Evalb ![x] := by
  simp [conjunction]

theorem conjunction_idem (C D : Carrier) :
    predicateIdem 𝗣𝗔 (conjunction C D) = predicateIdem 𝗣𝗔 C ⊓ predicateIdem 𝗣𝗔 D := by
  apply Idem.ext
  apply CodedHom.ext
  apply programClass_ext 𝗣𝗔
  intro M _ _ x y
  change SyntacticModel.programRelation 𝗣𝗔 M (predicateClass 𝗣𝗔 (conjunction C D)) x y ↔
    SyntacticModel.programRelation 𝗣𝗔 M (predicateClass 𝗣𝗔 D * predicateClass 𝗣𝗔 C) x y
  rw [predicateClass_model, conjunction_eval, SyntacticModel.programRelation_mul]
  simp only [predicateClass_model]
  constructor
  · rintro ⟨⟨hC, hD⟩, rfl⟩
    exact ⟨_, ⟨hC, rfl⟩, hD, rfl⟩
  · rintro ⟨z, ⟨hC, rfl⟩, hD, rfl⟩
    exact ⟨⟨hC, hD⟩, rfl⟩

def disjointSentence (C D : Carrier) : ArithmeticSentence := ∀¹ (∼(C.val ⋏ D.val))

/-- Proposition D.3, including the full PA proof and both empty standard domains. -/
theorem standard_separability_counterexample :
    ∃ C D : Carrier, (𝗣𝗔 ⊢ disjointSentence C D) ∧
      (∀ n : ℕ, ¬ C.val.Evalb ![n]) ∧ (∀ n : ℕ, ¬ D.val.Evalb ![n]) ∧
      Inseparable (predicateIdem 𝗣𝗔 C) (predicateIdem 𝗣𝗔 D) := by
  refine ⟨conjunction guard alpha, conjunction guard beta, ?_, ?_, ?_, ?_⟩
  · apply complete.{0} 𝗣𝗔
    intro M _ _
    simp only [models_iff, disjointSentence, Semiformula.eval_all,
      LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.and_eq, conjunction_eval]
    intro x hx
    exact output_disjoint x ⟨hx.1.2, hx.2.2⟩
  · intro n hn
    exact guard_nat n ((conjunction_eval _ _ n).mp hn).1
  · intro n hn
    exact guard_nat n ((conjunction_eval _ _ n).mp hn).1
  · rw [conjunction_idem, conjunction_idem, ArithmeticDiagonalSplitting.alpha_idem,
      ArithmeticDiagonalSplitting.beta_idem]
    exact guarded_inseparable

/-- The closed sentence used as the constant guard of a unary predicate. -/
def proofExists : 𝚺₁.Semisentence 0 := .mkSigma “∃ p, !(ProofSearch.proofTarget 𝗣𝗔 ⊥).sigma p”

def reflexivePredicate : Carrier := .mkSigma “x. x = x”

/-- The two standard domains of the illustrative pair are empty and universal. -/
theorem guard_reflexive_standard_domains :
    {n : ℕ | guard.val.Evalb ![n]} = ∅ ∧
      {n : ℕ | reflexivePredicate.val.Evalb ![n]} = Set.univ := by
  constructor
  · exact Set.eq_empty_iff_forall_notMem.mpr guard_nat
  · ext n
    simp [reflexivePredicate]

/-- For the constant proof guard and x = x, universal disjointness says precisely
that PA has no proof of falsity. This equivalence is provable in PA. -/
theorem guard_reflexive_disjoint_iff_absence :
    𝗣𝗔 ⊢ disjointSentence guard reflexivePredicate 🡘 ∼proofExists.val := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff, disjointSentence, guard, reflexivePredicate, proofExists]

theorem nonproof_iff_consistency : 𝗣𝗔 ⊢ ∼proofExists.val 🡘 𝗣𝗔.consistent.val := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := consequence_iff.mp (Theory.Proof.sound (proofBot_consistency_bridge 𝗣𝗔)) M inferInstance
  simpa [models_iff, proofExists] using h

theorem guard_reflexive_disjoint_unprovable :
    𝗣𝗔 ⊬ disjointSentence guard reflexivePredicate := by
  intro h
  apply consistent_unprovable 𝗣𝗔
  cl_prover [h, guard_reflexive_disjoint_iff_absence, nonproof_iff_consistency]

end CategoricalEssentialIncompleteness.V46.StandardSeparability
