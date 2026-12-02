/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedSyntaxAlgebra
public import CategoricalEssentialIncompleteness.V46SyntacticSyntaxSimulation

/-! # Sources and targets of the syntax stack edges in Proposition 6.5 -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : DecidableEq M := Classical.decEq M

/-- Adjoin the required premise sorts above the lower stack. The last
argument lies at the top. -/
def source : RawPolynomial → M → M → M
  | .term,_,s => adjoin 0 s
  | .formula,_,s => adjoin 1 s
  | .unit,_,s | .coefficient _,_,s => s
  | .product a b,u,s => source b (π₂ u) (source a (π₁ u) s)
  | .sum a b,u,s => if π₂ u = 0 then source a (π₁ u) s else source b (π₁ u) s

theorem sorts_child (q : RawPolynomial) (u tail : M) :
    sorts (childStack q u tail) = source q u (sorts tail) := by
  induction q generalizing u tail with
  | term | formula | unit | coefficient => simp [childStack,source]
  | product a b ha hb => simp [childStack,source,hb,ha]
  | sum a b ha hb => by_cases h : π₂ u = 0 <;> simp [childStack,source,h,ha,hb]

theorem source_shape (q : RawPolynomial) (u tail : M) :
    source q (shape q u) tail = source q u tail := by
  induction q generalizing u tail with
  | term | formula | unit | coefficient => rfl
  | product a b ha hb => simp [source,shape,ha,hb]
  | sum a b ha hb => by_cases h : π₂ u = 0 <;> simp [source,shape,h,ha,hb]

theorem shape_of_record (q : RawPolynomial) (s : M)
    (h : (rawCarrier zeroCarrier zeroCarrier q).val.Evalb ![s]) : shape q s = s := by
  induction q generalizing s with
  | term | formula | unit => simpa [rawCarrier,zeroCarrier,shape,eq_comm] using h
  | coefficient => rfl
  | product a b ha hb =>
    obtain ⟨l,r,rfl,hl,hr⟩ := (rawCarrier_product_eval _ _ a b s).mp h
    simp [shape,ha l hl,hb r hr]
  | sum a b ha hb =>
    rcases (rawCarrier_sum_eval _ _ a b s).mp h with ⟨l,rfl,hl⟩ | ⟨r,rfl,hr⟩
    · simp [shape,ha l hl]
    · simp [shape,hb r hr]

def emptyValues (s : M) : M := (RecordExpression.pair (.number 0) .input).map s

@[simp] theorem sorts_emptyValues (s : M) : sorts (emptyValues s) = s := by
  induction s using adjoin_ISigma1.pi1_succ_induction
  · unfold emptyValues
    definability
  case nil => simp [emptyValues]
  case adjoin block tail ih =>
    simpa [emptyValues,RecordExpression.eval] using congrArg (adjoin block) ih

theorem source_iff (q : RawPolynomial) (s st tail : M)
    (h : (rawCarrier zeroCarrier zeroCarrier q).val.Evalb ![s]) :
    sorts st = source q s tail ↔
      ∃ u rest, refill q s st = adjoin u rest ∧ sorts rest = tail := by
  constructor
  · intro hs
    have same : sorts st = sorts (childStack q s (emptyValues tail)) := by simpa [sorts_child] using hs
    have hk := refill_sorts q s st _ same
    have hr := refill_shape q s (emptyValues tail) h
    rw [shape_of_record q s h] at hr
    rw [hr,remainderKey_adjoin,sorts_emptyValues] at hk
    rcases nil_or_adjoin (refill q s st) with hz | ⟨u,r,hu⟩
    · simp [hz] at hk
    · exact ⟨u,r,hu,by simpa [hu] using hk⟩
  · rintro ⟨u,r,hr,rfl⟩
    obtain ⟨hshape,hstack⟩ := refill_sound q s st u r hr
    rw [← hstack,sorts_child,← hshape,source_shape]

/-- The parser admits the next edge exactly when the current sort stack is
its source. The output sort is pushed onto its indicated lower stack. -/
theorem step_iff (a b : RawPolynomial) (f : Bool) (s st tail : M)
    (h : (rawCarrier zeroCarrier zeroCarrier (if f then b else a)).val.Evalb ![s]) :
    statusSort (step a b ⟪s,if f then 1 else 0⟫ (st+1)) =
      adjoin (if f then 1 else 0) tail + 1 ↔ sorts st = source (if f then b else a) s tail := by
  rw [source_iff _ _ _ _ h]
  cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
  · rcases nil_or_adjoin (refill a s st) with hz | ⟨v,r,hr⟩
    · simp [step,hz]
    · simp [step,hr]
  · rcases nil_or_adjoin (refill b s st) with hz | ⟨v,r,hr⟩
    · simp [step,hz]
    · simp [step,hr]

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
