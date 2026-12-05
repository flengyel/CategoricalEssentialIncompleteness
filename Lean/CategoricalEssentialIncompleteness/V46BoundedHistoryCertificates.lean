/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneLeastComputation
public import CategoricalEssentialIncompleteness.V46FiniteSigmaOne

/-! # A bounded computation test for the history evaluator

Put the history graph in existential prenex form. A certificate pairs its output
with a witness for the bounded matrix. Bounded verification and the output
projection give a least-computation presentation at the original program index.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.BoundedHistoryCertificates

def prenex : Prenex 𝚺 1 Empty 3 :=
  Classical.choose (exists_prenex_of_hierarchy 𝗣𝗔 UniformTrace.graph.sigma_prop)

def matrix : 𝚺₀.Semisentence 4 := .mkSigma prenex.sigmaInv.val prenex.sigmaInv.val_deltaZero

def computation : 𝚺₀.Semisentence 3 := .mkSigma
  “e x q. ∃ y < q+1, ∃ w < q+1, !pairDef.val q y w ∧ !matrix.val w e x y”

def output : 𝚺₀.Semisentence 2 := .mkSigma “q y. !pi₁Def.val y q”

def outputGraph : Graph := .mkSigma output.val output.sigma_prop.of_zero

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem matrix_eval (e x y : M) :
    UniformTrace.graph.val.Evalb ![e,x,y] ↔ ∃ w : M, matrix.val.Evalb ![w,e,x,y] := by
  have h : 𝗣𝗔 ⊢ ∀¹* (UniformTrace.graph.val 🡘 prenex.val) :=
    Classical.choose_spec (exists_prenex_of_hierarchy 𝗣𝗔 UniformTrace.graph.sigma_prop)
  exact (models_iff_of_provable_iff h M ![e,x,y]).trans (by simp [matrix])

@[simp] theorem output_eval (q y : M) : outputGraph.val.Evalb ![q,y] ↔ y = π₁ q := by
  simp [outputGraph,output]

theorem computation_eval (e x q : M) :
    computation.val.Evalb ![e,x,q] ↔ matrix.val.Evalb ![π₂ q,e,x,π₁ q] := by
  have h : computation.val.Evalb ![e,x,q] ↔
      ∃ y < q+1, ∃ w < q+1, q = ⟪y,w⟫ ∧ matrix.val.Evalb ![w,e,x,y] := by
    simp [computation]
  rw [h]
  constructor
  · rintro ⟨y,_,w,_,rfl,hw⟩
    simpa using hw
  · exact fun hw => ⟨π₁ q, Arithmetic.lt_succ_iff_le.mpr (pi₁_le_self q),
      π₂ q, Arithmetic.lt_succ_iff_le.mpr (pi₂_le_self q), (pair_unpair q).symm, hw⟩

theorem accepted_output (e x q y : M) (hq : computation.val.Evalb ![e,x,q])
    (hy : outputGraph.val.Evalb ![q,y]) : UniformTrace.graph.val.Evalb ![e,x,y] := by
  obtain rfl := (output_eval q y).mp hy
  exact (matrix_eval e x _).mpr ⟨π₂ q,(computation_eval e x q).mp hq⟩

theorem outputs_agree (e x q r y z : M) (hq : computation.val.Evalb ![e,x,q])
    (hr : computation.val.Evalb ![e,x,r]) (hy : outputGraph.val.Evalb ![q,y])
    (hz : outputGraph.val.Evalb ![r,z]) : y = z :=
  UniformTrace.output_unique e x y z (accepted_output e x q y hq hy) (accepted_output e x r z hr hz)

theorem least_graph (e x y : M) :
    (KleeneComputation.graph computation outputGraph).val.Evalb ![e,x,y] ↔
      UniformTrace.graph.val.Evalb ![e,x,y] := by
  rw [KleeneComputation.graph_iff_computation computation outputGraph e x y
    (fun q => ⟨π₁ q,(output_eval q _).mpr rfl⟩) (outputs_agree e x)]
  constructor
  · rintro ⟨q,hq,hy⟩
    exact accepted_output e x q y hq hy
  · intro h
    obtain ⟨w,hw⟩ := (matrix_eval e x y).mp h
    refine ⟨⟪y,w⟫,(computation_eval e x _).mpr ?_,(output_eval _ _).mpr ?_⟩ <;> simp [hw]

end Models

def graphSentence : ArithmeticSentence :=
  let L := KleeneComputation.graph computation outputGraph
  let H := UniformTrace.graph
  “∀ e x y, !L.val e x y ↔ !H.val e x y”

theorem least_graph_PA : 𝗣𝗔 ⊢ graphSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,graphSentence] using least_graph (M := M)

end CategoricalEssentialIncompleteness.V46.BoundedHistoryCertificates
