/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxPathEndpoints

/-! # Constructor words and composable paths of sort stacks in Proposition 6.5

An edge records its constructor label and the stack below its premises.
Induction on the prefix length identifies the parser stack with the target
of each prefix, including prefixes of nonstandard length in a model of PA. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (a b : RawPolynomial)

/-- Every label belongs to its constructor and every edge starts at the
target of the preceding prefix. The empty prefix starts at the empty stack. -/
def Composable (p : M) : Prop :=
  ∀ i < len p, (recordCarrier a b).val.Evalb ![π₁ (nth p i)] ∧
    before p i = nodeSource a b (π₁ (nth p i)) (π₂ (nth p i))

private theorem step_at_source (r state lower previous : M)
    (hr : (recordCarrier a b).val.Evalb ![r]) (hs : statusSort state = previous + 1) :
    statusSort (step a b r state) = adjoin (π₂ r) lower + 1 ↔
      previous = nodeSource a b r lower := by
  rcases zero_or_succ state with rfl | ⟨stack, rfl⟩
  · simp at hs
  · have he : sorts stack = previous := by simpa using hs
    rw [← he]
    exact admissible_step a b r stack lower hr

theorem composable_recording (w : M) (hc : (coefficients a b).val.Evalb ![w])
    (hw : run a b w 1 ≠ 0) : Composable a b (decorate a b w) := by
  rw [coefficients, ← FiniteSigmaOne.finite_membership_model,
    FiniteSigmaOne.allEntriesCondition_eval] at hc
  intro i hi
  rw [length_decorate] at hi
  rw [entry_decorate a b w i hi]
  simp only [pi₁_pair, pi₂_pair]
  refine ⟨hc i hi, ?_⟩
  have hbefore := before_decorate a b w i (le_of_lt hi) hw
  have hafter := before_decorate a b w (i+1) (Arithmetic.succ_le_iff_lt.mpr hi) hw
  rw [prefix_succ, before_next, entry_decorate a b w i hi] at hafter
  exact (step_at_source a b _ _ _ _ (hc i hi) hbefore).mp (by simpa [target] using hafter)

/-- Reading the labels recovers every sort stack along the given path. -/
theorem read_prefix (p : M) (hp : Composable a b p) (i : M) (hi : i ≤ len p) :
    statusSort (runPrefix a b (labels p) i 1) = before p i + 1 := by
  induction i using ISigma1.pi1_succ_induction
  · let state (j : M) := statusSort (runPrefix a b (labels p) j 1)
    have he : (fun j : M => j ≤ len p → state j = before p j + 1) =
        (fun j : M => j ≤ len p →
          (j = 0 ∧ state j = 1) ∨ (j ≠ 0 ∧ state j = target (nth p (j-1)) + 1)) := by
      funext j
      by_cases hj : j = 0 <;> simp [before, hj]
    change 𝚷₁-Predicate (fun j : M => j ≤ len p → state j = before p j + 1)
    rw [he]
    dsimp only [state, target]
    definability
  case zero => simp [statusSort]
  case succ i ih =>
    have hit : i < len p := Arithmetic.succ_le_iff_lt.mp hi
    obtain ⟨hrecord, hsource⟩ := hp i hit
    rw [prefix_succ, entry_labels p i hit, before_next]
    exact (step_at_source a b _ _ _ _ hrecord (ih (le_of_lt hit))).mpr hsource

theorem decorate_labels (p : M) (hp : Composable a b p) :
    decorate a b (labels p) = p := by
  apply nth_ext' (len p) (by simp) rfl
  intro i hi
  rw [entry_decorate a b _ i (by simpa using hi), entry_labels p i hi]
  have h := read_prefix a b p hp (i+1) (Arithmetic.succ_le_iff_lt.mpr hi)
  rw [before_next] at h
  simp only [lowerAt, h, target, add_tsub_cancel_right, sndIdx_adjoin, pair_unpair]

theorem labels_coefficients (p : M) (hp : Composable a b p) :
    (coefficients a b).val.Evalb ![labels p] := by
  rw [coefficients, ← FiniteSigmaOne.finite_membership_model,
    FiniteSigmaOne.allEntriesCondition_eval]
  intro i hi
  rw [length_labels] at hi
  rw [entry_labels p i hi]
  exact (hp i hi).1

/-- The two descriptions of an accepted word agree at either output sort. -/
theorem word_iff_path (sort : Bool) (w : M) :
    (carrier sort a b).val.Evalb ![w] ↔
      ∃ p : M, Composable a b p ∧ labels p = w ∧
        before p (len p) = adjoin (if sort then 1 else 0) 0 := by
  constructor
  · intro h
    obtain ⟨hc, hr⟩ := (carrier_eval sort a b w).mp h
    have hn : run a b w 1 ≠ 0 := by simp [hr]
    refine ⟨decorate a b w, composable_recording a b w hc hn, labels_decorate a b w, ?_⟩
    rw [length_decorate]
    have he := before_decorate a b w (len w) (by rfl) hn
    change statusSort (run a b w 1) = _ at he
    simpa [hr] using he.symm
  · rintro ⟨p, hp, rfl, ht⟩
    apply (carrier_iff_singleton sort a b (labels p)).mpr
    refine ⟨labels_coefficients a b p hp, ?_⟩
    have he := read_prefix a b p hp (len p) (by rfl)
    rw [ht, ← length_labels p] at he
    change statusSort (run a b (labels p) 1) = _ at he
    rcases zero_or_succ (run a b (labels p) 1) with hz | ⟨stack, hs⟩
    · simp [hz] at he
    · have hstack : sorts stack = adjoin (if sort then 1 else 0) 0 := by simpa [hs] using he
      rcases nil_or_adjoin stack with hnil | ⟨block, tail, hcons⟩
      · simp [hnil] at hstack
      · have hparts := (adjoin_inj _ _ _ _).mp (by simpa only [hcons, sorts_adjoin] using hstack)
        have hnil := (sorts_eq_zero tail).mp hparts.2
        exact ⟨π₁ block, by simp [hs, hcons, hnil, ← hparts.1, pair_unpair]⟩

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
