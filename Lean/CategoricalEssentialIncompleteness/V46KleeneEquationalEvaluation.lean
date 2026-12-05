/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrincipalConclusionPA
public import CategoricalEssentialIncompleteness.V46CertificateParameters

/-! # Arithmetical evaluation with the raw equational deduction number

Df12 checks the deduction tree. Df13 checks its principal function,
input and output numeral. Df15 reads the raw code using the exponents
at two and five and the inverse numeral. The arithmetic formula selects
the least successful raw deduction in the original order. At standard arguments
it gives Kleene's unary equational graph. A program of the history evaluator
computes this fixed arithmetic graph for every internal index.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open scoped Classical

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetization
open Rules

def successful : 𝚺₁.Semisentence 3 := .mkSigma “z x w.
  !deductionGraph.sigma.val w z ∧ !conclusionDefinition.sigma.val z x w”

def successfulPi : 𝚷₁.Semisentence 3 := .mkPi “z x w.
  !deductionGraph.pi.val w z ∧ !conclusionDefinition.pi.val z x w”

def least : 𝚺₁.Semisentence 3 :=
  .mkSigma “z x w. !successful.val z x w ∧ ∀ r < w, ¬!successfulPi.val z x r”

abbrev output := KleeneEquational.Arithmetic.rawOutputGraph

def graph : 𝚺₁.Semisentence 3 := .mkSigma “e x y. ∃ q, !least.val e x q ∧ !output.val q y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem successful_eval (z x w : M) : successful.val.Evalb ![z,x,w] ↔
    derives z w ∧ concludes z x w := by
  simp [successful,deductionGraph_sigma,conclusion_sigma]

theorem successfulPi_eval (z x w : M) : successfulPi.val.Evalb ![z,x,w] ↔
    successful.val.Evalb ![z,x,w] := by
  simp [successfulPi,deductionGraph_pi,conclusion_pi,successful_eval]

@[simp] theorem least_eval (e x q : M) : least.val.Evalb ![e,x,q] ↔
    successful.val.Evalb ![e,x,q] ∧ ∀ r < q, ¬ successful.val.Evalb ![e,x,r] := by
  simp [least,successfulPi_eval]

theorem successful_output {e x q : M} (h : successful.val.Evalb ![e,x,q]) (y : M) :
    output.val.Evalb ![q,y] ↔ right (root q)=KleeneEquational.Arithmetic.numeralValue y :=
  concludes_output ((successful_eval _ _ _).mp h).2 y

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[simp] theorem graph_eval (e x y : M) : graph.val.Evalb ![e,x,y] ↔
    ∃ q : M, least.val.Evalb ![e,x,q] ∧ output.val.Evalb ![q,y] := by simp [graph,-least_eval]

theorem least_unique {e x q r : M} (hq : least.val.Evalb ![e,x,q]) (hr : least.val.Evalb ![e,x,r]) : q=r := by
  have a := (least_eval e x q).mp hq
  have b := (least_eval e x r).mp hr
  rcases lt_trichotomy q r with h | h | h
  · exact (b.2 q h a.1).elim
  · exact h
  · exact (a.2 r h b.1).elim

theorem functional (e x y v : M) (hy : graph.val.Evalb ![e,x,y]) (hv : graph.val.Evalb ![e,x,v]) : y=v := by
  obtain ⟨q,hq,ho⟩ := (graph_eval _ _ _).mp hy
  obtain ⟨r,hr,hv⟩ := (graph_eval _ _ _).mp hv
  obtain rfl := least_unique hq hr
  exact (KleeneEquational.Arithmetic.output_existsUnique q).unique ho hv
end Models

theorem successful_nat (e x q : ℕ) : successful.val.Evalb ![e,x,q] ↔ successfulDeduction e x q := by
  simp [successful_eval,derives_nat,concludes_nat,successfulDeduction]

theorem least_nat (e x q : ℕ) : least.val.Evalb ![e,x,q] ↔ leastDeduction e x q := by
  simp [leastDeduction,successful_nat]

theorem output_nat (q y : ℕ) : output.val.Evalb ![q,y] ↔ y = rawOutput q :=
  KleeneEquational.Arithmetic.output_nat q y

theorem graph_nat (e x y : ℕ) : graph.val.Evalb ![e,x,y] ↔ evaluation e x y := by
  simp only [graph_eval,least_nat,output_nat,evaluation,eq_comm]

def factSentence (x y : ℕ) : 𝚺₁.Sentence :=
  .mkSigma “!graph.val !!(singletonFact x y) !!x !!y”

theorem fact_numerals_PA (x y : ℕ) : 𝗣𝗔 ⊢ (factSentence x y).val := by
  apply sigma_one_completeness (factSentence x y).sigma_prop
  have h := (graph_nat _ _ _).mpr ((fact_evaluation x y y).mpr rfl)
  simpa [models_iff,factSentence,numeral_eq_natCast_app,natCast_nat] using h

def pairedGraph : 𝚺₁.Semisentence 2 := let P := ExponentialPairing.graph
  .mkSigma “p y. ∃ e x, !P.val p e x ∧ !graph.val e x y”

theorem paired_at {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y : M) :
    pairedGraph.val.Evalb ![ExponentialPairing.code e x,y] ↔ graph.val.Evalb ![e,x,y] := by
  have h : pairedGraph.val.Evalb ![ExponentialPairing.code e x,y] ↔ ∃ a b : M,
      ExponentialPairing.code e x = ExponentialPairing.code a b ∧ graph.val.Evalb ![a,b,y] := by
    simp [pairedGraph,-graph_eval]
  rw [h]
  constructor
  · rintro ⟨a,b,hp,hg⟩
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective hp
    exact hg
  · exact fun hg => ⟨e,x,rfl,hg⟩

theorem paired_functional : 𝗣𝗔 ⊢ functionalSentence pairedGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y v hy hv
  obtain ⟨e,x,rfl⟩ := ExponentialPairing.code_surjective p
  exact functional e x y v ((paired_at _ _ _).mp hy) ((paired_at _ _ _).mp hv)

def compilerIndex : ℕ := SyntacticSearch.searchIndex pairedGraph

def compile {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : M) : M :=
  CertificateParameters.specialize (compilerIndex : M) e

theorem compile_primrec : Primrec (compile : ℕ → ℕ) :=
  CertificateParameters.specialize_primrec.comp (Primrec.const _) Primrec.id

def compilerGraph : 𝚺₁.Semisentence 2 := let S := CertificateParameters.specializationGraph
  .mkSigma “e j. !S.val j !!compilerIndex e”

@[simp] theorem compilerGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e j : M) :
    compilerGraph.val.Evalb ![e,j] ↔ j = compile e := by simp [compilerGraph,compile,numeral_eq_natCast_app]

theorem compile_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y : M) :
    UniformTrace.graph.val.Evalb ![compile e,x,y] ↔ graph.val.Evalb ![e,x,y] := by
  rw [compile, CertificateParameters.specialize_eval]
  exact (CertificateParameters.search_graph pairedGraph paired_functional _ _).trans (paired_at e x y)

def compilerSentence : ArithmeticSentence := let H := UniformTrace.graph
  “(∀ e, ∃! j, !compilerGraph.val e j) ∧
    ∀ e j x y, !compilerGraph.val e j → (!H.val j x y ↔ !graph.val e x y)”

theorem compiler_PA : 𝗣𝗔 ⊢ compilerSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,compilerSentence,-graph_eval]
  rintro e _ x y rfl
  exact compile_eval e x y

end CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetization
