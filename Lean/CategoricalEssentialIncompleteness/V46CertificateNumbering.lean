/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46BoundedHistoryCertificates
public import CategoricalEssentialIncompleteness.V46KleeneNumberingComparison

/-! # A computation numbering with a bounded test and a total output reader

For the history evaluator, a computation code is a pair. Its first component records
the program and input. Its second records the output and a witness for a bounded
matrix. Among the matrices whose existential closure PA proves equivalent to the
history graph, choose the one with the least formula code. The output reader
returns zero on invalid codes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.CertificateNumbering

def matrixSentence (B : 𝚺₀.Semisentence 4) : ArithmeticSentence := let H := UniformTrace.graph
  “∀ e x y, !H.val e x y ↔ ∃ w, !B.val w e x y”

def admissibleCode (n : ℕ) : Prop :=
  ∃ B : 𝚺₀.Semisentence 4, Encodable.encode B.val = n ∧ 𝗣𝗔 ⊢ matrixSentence B

theorem exists_matrix_code : ∃ n, admissibleCode n := by
  refine ⟨_,BoundedHistoryCertificates.matrix,rfl,?_⟩
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,matrixSentence] using BoundedHistoryCertificates.matrix_eval (M := M)

open scoped Classical

def matrixCode : ℕ := Nat.find exists_matrix_code

def matrix : 𝚺₀.Semisentence 4 := Classical.choose (Nat.find_spec exists_matrix_code)

theorem matrix_code : Encodable.encode matrix.val = matrixCode :=
  (Classical.choose_spec (Nat.find_spec exists_matrix_code)).1

theorem matrix_unique (B : 𝚺₀.Semisentence 4)
    (h : Encodable.encode B.val = matrixCode) : B.val = matrix.val :=
  Encodable.encode_injective (h.trans matrix_code.symm)

theorem matrix_least (B : 𝚺₀.Semisentence 4) (h : 𝗣𝗔 ⊢ matrixSentence B) :
    matrixCode ≤ Encodable.encode B.val := Nat.find_min' exists_matrix_code ⟨B,rfl,h⟩

theorem matrix_PA : 𝗣𝗔 ⊢ matrixSentence matrix :=
  (Classical.choose_spec (Nat.find_spec exists_matrix_code)).2

def computation : 𝚺₀.Semisentence 3 := .mkSigma
  “e x q. ∃ p < q+1, ∃ r < q+1, !pairDef.val q p r ∧ !pairDef.val p e x ∧
    ∃ y < r+1, ∃ w < r+1, !pairDef.val r y w ∧ !matrix.val w e x y”

def valid : 𝚺₀.Semisentence 1 := .mkSigma
  “q. ∃ e < q+1, ∃ x < q+1, !computation.val e x q”

def output : 𝚺₀.Semisentence 2 := .mkSigma
  “q y. (!valid.val q ∧ ∃ r < q+1, !pi₂Def.val r q ∧ !pi₁Def.val y r) ∨
    (¬!valid.val q ∧ y = 0)”

def outputGraph : Graph := .mkSigma output.val output.sigma_prop.of_zero

abbrev graph : 𝚺₁.Semisentence 3 := KleeneComputation.graph computation outputGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem matrix_eval (e x y : M) : UniformTrace.graph.val.Evalb ![e,x,y] ↔
    ∃ w : M, matrix.val.Evalb ![w,e,x,y] := by
  have hm := consequence_iff.mp (Theory.Proof.sound matrix_PA) M inferInstance
  have he : ∀ e x y : M, UniformTrace.graph.val.Evalb ![e,x,y] ↔
      ∃ w : M, matrix.val.Evalb ![w,e,x,y] := by
    simpa [models_iff,matrixSentence] using hm
  exact he e x y

theorem computation_eval (e x q : M) : computation.val.Evalb ![e,x,q] ↔
    π₁ q = ⟪e,x⟫ ∧ matrix.val.Evalb ![π₂ (π₂ q),e,x,π₁ (π₂ q)] := by
  have he : computation.val.Evalb ![e,x,q] ↔
      ∃ p ≤ q, ∃ r ≤ q, q = ⟪p,r⟫ ∧ p = ⟪e,x⟫ ∧
        ∃ y ≤ r, ∃ w ≤ r, r = ⟪y,w⟫ ∧ matrix.val.Evalb ![w,e,x,y] := by
    simp [computation,Arithmetic.lt_succ_iff_le]
  rw [he]
  constructor
  · rintro ⟨p,_,r,_,rfl,hp,y,_,w,_,rfl,hw⟩
    simpa using And.intro hp hw
  · rintro ⟨hp,hw⟩
    exact ⟨π₁ q,pi₁_le_self q,π₂ q,pi₂_le_self q,(pair_unpair q).symm,hp,
      π₁ (π₂ q),pi₁_le_self _,π₂ (π₂ q),pi₂_le_self _,(pair_unpair _).symm,hw⟩

theorem valid_eval (q : M) : valid.val.Evalb ![q] ↔
    computation.val.Evalb ![π₁ (π₁ q),π₂ (π₁ q),q] := by
  have he : valid.val.Evalb ![q] ↔ ∃ e ≤ q, ∃ x ≤ q, computation.val.Evalb ![e,x,q] := by
    simp [valid,Arithmetic.lt_succ_iff_le]
  rw [he]
  constructor
  · rintro ⟨e,_,x,_,h⟩
    have hp := ((computation_eval e x q).mp h).1
    simpa only [hp,pi₁_pair,pi₂_pair] using h
  · intro h
    exact ⟨_,le_trans (pi₁_le_self _) (pi₁_le_self q),_,
      le_trans (pi₂_le_self _) (pi₁_le_self q),h⟩

theorem valid_of_computation (e x q : M) (h : computation.val.Evalb ![e,x,q]) :
    valid.val.Evalb ![q] := by
  have hp := ((computation_eval e x q).mp h).1
  apply (valid_eval q).mpr
  simpa only [hp,pi₁_pair,pi₂_pair] using h

def readOutput (q : M) : M := by
  classical
  exact if valid.val.Evalb ![q] then π₁ (π₂ q) else 0

@[simp] theorem output_eval (q y : M) : outputGraph.val.Evalb ![q,y] ↔ y = readOutput q := by
  classical
  by_cases h : valid.val.Evalb ![q] <;>
    simp [outputGraph,output,readOutput,h,Arithmetic.lt_succ_iff_le,pi₂_le_self]

theorem accepted_output (e x q y : M) (hq : computation.val.Evalb ![e,x,q])
    (hy : outputGraph.val.Evalb ![q,y]) : UniformTrace.graph.val.Evalb ![e,x,y] := by
  have hv := valid_of_computation e x q hq
  have he : y = π₁ (π₂ q) := by simpa [readOutput,hv] using (output_eval q y).mp hy
  subst y
  exact (matrix_eval e x _).mpr ⟨_,((computation_eval e x q).mp hq).2⟩

theorem least_graph (e x y : M) :
    graph.val.Evalb ![e,x,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y] := by
  rw [KleeneComputation.graph_iff_computation computation outputGraph e x y
    (fun q => ⟨_,(output_eval q _).mpr rfl⟩)
    (fun q r z w hq hr hz hw => UniformTrace.output_unique e x z w
      (accepted_output e x q z hq hz) (accepted_output e x r w hr hw))]
  constructor
  · rintro ⟨q,hq,hy⟩
    exact accepted_output e x q y hq hy
  · intro h
    obtain ⟨w,hw⟩ := (matrix_eval e x y).mp h
    let q := ⟪⟪e,x⟫,⟪y,w⟫⟫
    have hq : computation.val.Evalb ![e,x,q] := (computation_eval e x q).mpr (by simp [q,hw])
    refine ⟨q,hq,(output_eval q y).mpr ?_⟩
    simp [readOutput,valid_of_computation e x q hq,q]

theorem output_invalid (q : M) (h : ¬ valid.val.Evalb ![q]) : readOutput q = 0 := by
  simp [readOutput,h]

end Models

def graphSentence : ArithmeticSentence := let H := UniformTrace.graph
  “∀ e x y, !graph.val e x y ↔ !H.val e x y”

theorem least_graph_PA : 𝗣𝗔 ⊢ graphSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,graphSentence] using least_graph (M := M)

theorem output_functional : 𝗣𝗔 ⊢ functionalSentence outputGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,functionalSentence_eval]

end CategoricalEssentialIncompleteness.V46.CertificateNumbering
