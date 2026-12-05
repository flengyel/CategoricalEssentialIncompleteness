/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxPathRecording

/-! # Composability of a word of labelled stack edges -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : DecidableEq M := Classical.decEq M

def labels (p : M) : M := (RecordExpression.first .input).map p
@[simp] theorem length_labels (p : M) : len (labels p) = len p := by simp [labels]
theorem entry_labels (p i : M) (hi : i < len p) : nth (labels p) i = π₁ (nth p i) := by
  simp [labels,RecordExpression.nth_map _ _ _ hi,RecordExpression.eval]

variable (a b : RawPolynomial)

def decorate (w : M) : M := recordPrefix a b w w (len w)
@[simp] theorem length_decorate (w : M) : len (decorate a b w) = len w := by simp [decorate]
theorem entry_decorate (w i : M) (hi : i < len w) :
    nth (decorate a b w) i = ⟪nth w i,lowerAt a b w i⟫ := entry_prefix a b w w _ i hi

@[simp] theorem labels_decorate (w : M) : labels (decorate a b w) = w := by
  apply nth_ext' (len w) (by simp) rfl
  intro i hi
  rw [entry_labels _ _ (by simpa using hi),entry_decorate _ _ _ _ hi]
  simp

def nodeSource (r t : M) := if π₂ r = 0 then source a (π₁ r) t else source b (π₁ r) t
def target (edge : M) : M := adjoin (π₂ (π₁ edge)) (π₂ edge)

/-- The target of the preceding edge, with the empty starting stack at index zero. -/
def before (p i : M) : M := if i = 0 then 0 else target (nth p (i-1))
@[simp] theorem before_zero (p : M) : before p 0 = 0 := by simp [before]
@[simp] theorem before_next (p i : M) : before p (i+1) = target (nth p i) := by simp [before]

theorem admissible_step (r st t : M) (h : (recordCarrier a b).val.Evalb ![r]) :
    statusSort (step a b r (st+1)) = adjoin (π₂ r) t + 1 ↔ sorts st = nodeSource a b r t := by
  obtain ⟨s,k,rfl⟩ : ∃ s k : M, r = ⟪s,k⟫ := ⟨_,_,(pair_unpair r).symm⟩
  rcases (recordCarrier_eval a b _).mp h with ⟨hk,hs⟩ | ⟨hk,hs⟩
  · have h0 : k = 0 := by simpa using hk
    subst k
    simpa [nodeSource] using step_iff a b false s st t (by simpa using hs)
  · have h1 : k = 1 := by simpa using hk
    subst k
    simpa [nodeSource] using step_iff a b true s st t (by simpa using hs)

theorem step_target (r state : M) (hn : step a b r state ≠ 0) :
    statusSort (step a b r state) = adjoin (π₂ r)
      (sndIdx (statusSort (step a b r state) - 1)) + 1 := by
  rcases zero_or_succ state with rfl | ⟨st,rfl⟩
  · simp at hn
  by_cases h0 : π₂ r = 0
  · rcases nil_or_adjoin (refill a (π₁ r) st) with hz | ⟨u,t,hr⟩
    · simp [step,h0,hz] at hn
    · simp [step,h0,hr]
  · by_cases h1 : π₂ r = 1
    · rcases nil_or_adjoin (refill b (π₁ r) st) with hz | ⟨u,t,hr⟩
      · simp [step,h1,hz] at hn
      · simp [step,h1,hr]
    · simp [step,h0,h1] at hn

/-- Failure is absorbing through any further internal number of steps. -/
theorem failed_prefix (w i k : M) (h : runPrefix a b w i 1 = 0) :
    runPrefix a b w (i+k) 1 = 0 := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using h
  case succ k ih => rw [← add_assoc,prefix_succ,ih,step_zero]

theorem successful_prefix (w i : M) (hi : i ≤ len w) (h : run a b w 1 ≠ 0) :
    runPrefix a b w i 1 ≠ 0 := by
  intro hz
  have hb := failed_prefix a b w i (len w-i) hz
  rw [add_tsub_cancel_of_le hi] at hb
  exact h hb

theorem before_decorate (w i : M) (hi : i ≤ len w) (h : run a b w 1 ≠ 0) :
    statusSort (runPrefix a b w i 1) = before (decorate a b w) i + 1 := by
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · simp [statusSort]
  · have hj : j < len w := lt_of_lt_of_le (by simp) hi
    have hn := successful_prefix a b w (j+1) hi h
    rw [prefix_succ] at hn
    have ht := step_target a b _ _ hn
    rw [before_next,entry_decorate _ _ _ _ hj]
    simpa [target,lowerAt] using ht

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
