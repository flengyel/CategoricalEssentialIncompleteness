/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationTuplePA
public import CategoricalEssentialIncompleteness.V46KleenePrincipalComputationPA
public import CategoricalEssentialIncompleteness.V46KleeneSingletonSystemPA

/-! # A uniform section of Kleene's equational evaluator

The singleton system with equation `f(numeral x) = numeral y` computes `y`
at `x`. The parameters, the deduction and its leastness range over a model
of PA. The singleton program and its initial deduction have the same code.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
open KleeneEquational.Arithmetic

section Models

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem least_leaf_of_singleton {c w : M} (hw : derives (power 2 c) w) : power 2 c ≤ w := by
  let z := power (2 : M) c
  let D : 𝚺₁.Semiformula M 2 := deductionTest.sigma.rew Rew.emb
  have hd : 𝚺₁-Predicate (fun q : M => derives z q) :=
    ⟨.mkSigma “q. !D.val q &z”, by intro v; simp [D]⟩
  obtain ⟨q, hq, hmin⟩ := InductionOnHierarchy.least_number 𝚺 1 hd (x := w) hw
  have hqw : q ≤ w := le_of_not_gt fun h => hmin w h hw
  rcases (derives_rule z q).mp hq with hl | ⟨s, hs, _, hh⟩ | ⟨s, hs, t, _, _, hh, _⟩
  · obtain ⟨d, hm, he⟩ := (isInitial_iff z q).mp hl
    obtain ⟨_, rfl⟩ := (memberAt_power c d).mp hm
    exact he ▸ hqw
  · exact (hmin s hs hh).elim
  · exact (hmin s hs hh).elim

private theorem base_letter (b : ℕ) : letter b (b : M) :=
  ⟨0, FFL.FirstOrder.Arithmetic.zero_le _, (Rules.symbolValue_zero _ _).symm⟩

private theorem succ_term {a : M} (ha : term a) : term (unaryApplicationNumber 21 a) := by
  let z := unaryApplicationNumber (21 : M) a
  have hl : length z = 2 := application_length (by norm_num) (term_pos ha)
  have hp : primeProduct z (length z) = z := by
    rw [hl, primeProduct_two, application_head, application_argument]
  apply (term_iff z).mpr
  refine .inr (.inr ⟨hp, .inl ⟨hl, application_head _ _, ?_, ?_⟩⟩)
  · exact coordinate_lt (unaryApplicationNumber_pos _ _) 1
  · change term (coordinate 1 (unaryApplicationNumber (21 : M) a))
    rw [application_argument]
    exact ha

theorem numeral_term (x : M) : term (numeralValue x) := by
  induction x using ISigma1.sigma1_succ_induction
  · let N : 𝚺₁.Semiformula M 2 := numeralGraph.rew Rew.emb
    let T : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
    exact ⟨.mkSigma “x. ∃ n, !N.val n x ∧ !T.val n”, by intro v; simp [N,T]⟩
  case zero => simpa only [numeral_zero] using (term_iff (23 : M)).mpr (.inl rfl)
  case succ x ih => simpa only [numeral_succ, unaryApplicationNumber] using succ_term ih

private theorem function_term {a : M} (ha : term a) : term (unaryApplicationNumber 29 a) := by
  let z := unaryApplicationNumber (29 : M) a
  have hl : length z = 2 := application_length (by norm_num) (term_pos ha)
  have hp : primeProduct z (length z) = z := by
    rw [hl, primeProduct_two, application_head, application_argument]
  apply (term_iff z).mpr
  refine .inr (.inr ⟨hp, .inr ⟨by rw [hl]; norm_num, ?_, ?_⟩⟩)
  · change letter 29 (coordinate 0 (unaryApplicationNumber (29 : M) a))
    rw [application_head]
    exact base_letter (M := M) 29
  · intro i hi
    rw [hl] at hi
    rcases lt_two_cases hi with rfl | rfl
    · exact .inl rfl
    · refine .inr ⟨coordinate_lt (unaryApplicationNumber_pos _ _) 1, ?_⟩
      change term (coordinate 1 (unaryApplicationNumber (29 : M) a))
      rw [application_argument]
      exact ha

def equation (x y : M) : M := equationNumber (unaryApplicationNumber 29 (numeralValue x)) (numeralValue y)
def program (x y : M) : M := power 2 (equation x y)

private theorem well_formed (x y : M) : equationOK (equation x y) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [equation, equation_left, equation_right]
  · simpa only [equation, equation_left] using function_term (numeral_term x)
  · simpa only [equation, equation_right] using numeral_term y

theorem least_computation (x y : M) : firstAccepted (program x y) x (program x y) := by
  let c := equation x y
  let z := program x y
  have hc : equationOK c := well_formed _ _
  have hd : derives z z := (derives_iff z z).mpr (.inl ((isInitial_singleton c c).mpr ⟨hc, rfl⟩))
  have h0 : coordinate 0 z = c := coordinate_zero_power c
  have h2 : coordinate 2 c = numeralValue y := equation_right _ _
  have hp : principalFunction z = 29 := by
    change coordinate 0 (coordinate 1 (finalEquation (power 2 c))) = 29
    rw [finalEquation_power (equationOK_pos hc)]
    change coordinate 0 (coordinate 1 (equationNumber _ _)) = 29
    rw [equation_left, application_head]
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · unfold principalConclusion
    rw [h0, h2, hp]
    refine ⟨base_letter 29, rfl, y, ?_, rfl⟩
    exact FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr (numeral_lower y)
  · intro t ht ha
    exact (not_le_of_gt ht) (least_leaf_of_singleton ha.1)

theorem evaluation_at (x y v : M) : computationGraph.val.Evalb ![program x y,x,v] ↔ v=y := by
  have h := least_computation x y
  have hy := (principalConclusion_output h.1.2 y).mpr (by
    rw [program, coordinate_zero_power, equation, equation_right])
  have hv := (computationGraph_eval _ _ _).mpr ⟨_, h, hy⟩
  exact ⟨fun h' => computation_functional h' hv, fun h' => h' ▸ hv⟩

end Models

def programGraph : 𝚺₁.Semisentence 3 := let P := powerGraph; let N := numeralGraph
  let E := Rules.conclusionShape
  .mkSigma “z x y. ∃ n c, !N.val n y ∧ !E.val c 29 x n ∧ !P.val z c 2”

@[simp] theorem programGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (z x y : M) :
    programGraph.val.Evalb ![z,x,y] ↔ z=program x y := by
  simp [programGraph, Rules.conclusionShape_eval, program, equation,
    Rules.expectedEquation, unaryApplicationNumber, numeral_eq_natCast_app]

def evaluationSentence (P G : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “∀ x y, (∃! z, !P.val z x y) ∧ ∀ z v, !P.val z x y → (!G.val z x v ↔ v=y)”

theorem evaluation_PA : 𝗣𝗔 ⊢ evaluationSentence programGraph computationGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff, evaluationSentence]
  rintro x y _ v rfl
  exact evaluation_at x y v

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
