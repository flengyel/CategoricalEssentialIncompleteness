/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CertificateStages
public import CategoricalEssentialIncompleteness.V46CertificateParameters

/-! # Composition and specialization for paired computation traces

The composition program in Lemma 6.1 searches pairs of traces for the inner and
outer computations. For the bounded computation test of `CertificateNumbering`,
the least successful pair yields the composite output in every model of PA.
The program for a fixed section computes the index obtained from two native
specializations, with the exponential pairing on inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.CertificateNumbering
open CertificateParameters

def compositionTest : 𝚺₀.Semisentence 4 := .mkSigma
  “f e x w. ∃ t < w+1, !pi₁Def.val t w ∧ ∃ u < w+1, !pi₂Def.val u w ∧
    ∃ m < t+1, !pi₂Def.val m t ∧ !pairedTrace.val e x t ∧ !pairedTrace.val f m u”

def compositionResult : 𝚺₁.Semisentence 4 := .mkSigma
  “f e x z. ∃ w, !compositionTest.val f e x w ∧
    (∀ r < w, ¬!compositionTest.val f e x r) ∧ ∃ u, !pi₂Def.val u w ∧ !pi₂Def.val z u”

def compositionSearch : Graph := let E := ExponentialPairing.graph
  .mkSigma “p z. ∃ v x f e, !E.val p v x ∧ !E.val v f e ∧ !compositionResult.val f e x z”

def compositionIndex : ℕ := SyntacticSearch.searchIndex compositionSearch

def sectionGraph (e : ℕ) : Graph := let S := specializationGraph
  .mkSigma “a p. !S.val p !!e a”

def sectionIndex (e : ℕ) : ℕ := SyntacticSearch.searchIndex (sectionGraph e)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem graph_functional (e x y z : M) (hy : graph.val.Evalb ![e,x,y])
    (hz : graph.val.Evalb ![e,x,z]) : y = z :=
  UniformTrace.output_unique e x y z ((least_graph e x y).mp hy) ((least_graph e x z).mp hz)

theorem compositionTest_eval (f e x w : M) : compositionTest.val.Evalb ![f,e,x,w] ↔
    pairedTrace.val.Evalb ![e,x,π₁ w] ∧ pairedTrace.val.Evalb ![f,π₂ (π₁ w),π₂ w] := by
  simp [compositionTest, Arithmetic.lt_succ_iff_le, pi₁_le_self, pi₂_le_self]

private theorem output_of_pair (f e x w : M) (h : compositionTest.val.Evalb ![f,e,x,w]) :
    ∃ y : M, graph.val.Evalb ![e,x,y] ∧ graph.val.Evalb ![f,y,π₂ (π₂ w)] := by
  obtain ⟨ht, hu⟩ := (compositionTest_eval f e x w).mp h
  exact ⟨π₂ (π₁ w), (graph_iff_pairedTrace _ _ _).mpr ⟨π₁ w, ht, rfl⟩,
    (graph_iff_pairedTrace _ _ _).mpr ⟨π₂ w, hu, rfl⟩⟩

theorem compositionResult_eval (f e x z : M) : compositionResult.val.Evalb ![f,e,x,z] ↔
    ∃ y : M, graph.val.Evalb ![e,x,y] ∧ graph.val.Evalb ![f,y,z] := by
  have hres : compositionResult.val.Evalb ![f,e,x,z] ↔ ∃ w : M,
      compositionTest.val.Evalb ![f,e,x,w] ∧ (∀ r < w, ¬ compositionTest.val.Evalb ![f,e,x,r]) ∧
      z = π₂ (π₂ w) := by simp [compositionResult]
  rw [hres]
  constructor
  · rintro ⟨w, hw, _, rfl⟩
    exact output_of_pair f e x w hw
  · rintro ⟨y, he, hf⟩
    obtain ⟨t, ht, hty⟩ := (graph_iff_pairedTrace e x y).mp he
    obtain ⟨u, hu, _⟩ := (graph_iff_pairedTrace f y z).mp hf
    have hpair : compositionTest.val.Evalb ![f,e,x,⟪t,u⟫] :=
      (compositionTest_eval _ _ _ _).mpr (by simpa only [pi₁_pair, pi₂_pair, hty] using And.intro ht hu)
    let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
    have hd : 𝚺₁.DefinablePred (fun w : M => compositionTest.val.Evalb ![f,e,x,w]) := by
      let C : 𝚺₀.Semiformula M 4 := compositionTest.rew Rew.emb
      exact ⟨.mkSigma “w. !C.val &f &e &x w”, by intro v; simp [C]⟩
    obtain ⟨w, hw, hmin⟩ := InductionOnHierarchy.least_number 𝚺 1 hd hpair
    obtain ⟨y', he', hf'⟩ := output_of_pair f e x w hw
    obtain rfl := graph_functional e x y y' he he'
    exact ⟨w, hw, hmin, graph_functional f y z _ hf hf'⟩

theorem compositionSearch_eval (f e x z : M) :
    compositionSearch.val.Evalb ![ExponentialPairing.code (ExponentialPairing.code f e) x,z] ↔
      ∃ y : M, graph.val.Evalb ![e,x,y] ∧ graph.val.Evalb ![f,y,z] := by
  let pair := ExponentialPairing.code (M := M)
  have h : compositionSearch.val.Evalb ![pair (pair f e) x,z] ↔
      ∃ v a g b : M, pair (pair f e) x = pair v a ∧ v = pair g b ∧
        compositionResult.val.Evalb ![g,b,a,z] := by simp [compositionSearch, pair]
  rw [h, ← compositionResult_eval]
  constructor
  · rintro ⟨v, a, g, b, hva, hgb, hz⟩
    obtain ⟨rfl, rfl⟩ := ExponentialPairing.code_injective hva
    obtain ⟨rfl, rfl⟩ := ExponentialPairing.code_injective hgb
    exact hz
  · exact fun hz => ⟨pair f e, x, f, e, rfl, rfl, hz⟩

end Models

theorem compositionSearch_functional : 𝗣𝗔 ⊢ functionalSentence compositionSearch := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, functionalSentence_eval]
  intro p z z' hz hz'
  obtain ⟨v, x, rfl⟩ := ExponentialPairing.code_surjective p
  obtain ⟨f, e, rfl⟩ := ExponentialPairing.code_surjective v
  obtain ⟨y, he, hf⟩ := (compositionSearch_eval f e x z).mp hz
  obtain ⟨y', he', hf'⟩ := (compositionSearch_eval f e x z').mp hz'
  obtain rfl := graph_functional e x y y' he he'
  exact graph_functional f y z z' hf hf'

theorem sectionGraph_functional (e : ℕ) : 𝗣𝗔 ⊢ functionalSentence (sectionGraph e) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff, functionalSentence_eval, sectionGraph]

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def compose (f e : M) : M := specialize (compositionIndex : M) (ExponentialPairing.code f e)

theorem composition_eval (f e x z : M) : graph.val.Evalb ![compose f e,x,z] ↔
    ∃ y : M, graph.val.Evalb ![e,x,y] ∧ graph.val.Evalb ![f,y,z] := by
  rw [least_graph, compose, specialize_eval]
  exact (search_graph compositionSearch compositionSearch_functional _ _).trans
    (compositionSearch_eval f e x z)

theorem section_eval (e : ℕ) (a p : M) : graph.val.Evalb ![(sectionIndex e : M),a,p] ↔
    p = specialize (e : M) a := by
  rw [least_graph]
  exact (search_graph (sectionGraph e) (sectionGraph_functional e) a p).trans
    (by simp [sectionGraph, numeral_eq_natCast_app])

end Models

theorem compose_primrec : Primrec₂ (compose : ℕ → ℕ → ℕ) :=
  specialize_primrec.comp (Primrec.const _) ExponentialPairing.code_primrec

def compositionGraph : 𝚺₁.Semisentence 3 := let E := ExponentialPairing.graph
  let S := specializationGraph
  .mkSigma “j f e. ∃ p, !E.val p f e ∧ !S.val j !!compositionIndex p”

@[simp] theorem compositionGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (j f e : M) : compositionGraph.val.Evalb ![j,f,e] ↔ j = compose f e := by
  simp [compositionGraph, compose, numeral_eq_natCast_app]

def evaluationLaws : ArithmeticSentence := let E := ExponentialPairing.graph
  let S := specializationGraph
  let C := compositionGraph
  “(∀ e x y z, !graph.val e x y → !graph.val e x z → y = z) ∧
    (∀ e x p y, !E.val p e x → (!graph.val !!UniformTrace.universalIndex p y ↔ !graph.val e x y)) ∧
    (∀ e a, ∃ j, !S.val j e a) ∧
    (∀ e a j p x y, !S.val j e a → !E.val p a x → (!graph.val j x y ↔ !graph.val e p y)) ∧
    (∀ f e, ∃ j, !C.val j f e) ∧
    ∀ f e j x z, !C.val j f e → (!graph.val j x z ↔ ∃ y, !graph.val e x y ∧ !graph.val f y z)”

theorem evaluation_PA : 𝗣𝗔 ⊢ evaluationLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff, evaluationLaws, numeral_eq_natCast_app, -KleeneComputation.graph_eval]
  refine ⟨graph_functional, ?_, ?_, ?_⟩
  · rintro e x _ y rfl
    exact (least_graph _ _ _).trans ((UniformTrace.universal_eval e x y).trans (least_graph e x y).symm)
  · rintro e a _ _ x y rfl rfl
    exact (least_graph _ _ _).trans
      ((specialize_eval e a x y).trans (least_graph e (ExponentialPairing.code a x) y).symm)
  · rintro f e _ x z rfl
    exact composition_eval f e x z

def sectionLaws (e : ℕ) : ArithmeticSentence := let S := specializationGraph
  “(∀ a p, !graph.val !!(sectionIndex e) a p ↔ !S.val p !!e a) ∧
    ∀ a, ∃ p, !graph.val !!(sectionIndex e) a p ∧ ∀ r, !graph.val !!(sectionIndex e) a r → r = p”

theorem section_PA (e : ℕ) : 𝗣𝗔 ⊢ sectionLaws e := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff, sectionLaws, numeral_eq_natCast_app, section_eval, -KleeneComputation.graph_eval]

end CategoricalEssentialIncompleteness.V46.CertificateNumbering
