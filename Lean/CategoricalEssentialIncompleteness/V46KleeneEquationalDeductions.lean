/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationInferences

/-! # Kleene's unary deduction predicate and the least derivation

Df12 admits an initial equation or the result of Df9 or Df10 with the
corresponding subdeductions. Df13 filters the conclusion to the principal
function at the given input. Section 57 selects the smallest successful
Gödel number. For a singleton closed numerical fact the initial deduction
is the smallest deduction from that system.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational

def unaryTree (w : ℕ) : Prop :=
  w = fixedPair (component 0 w) (component 1 w) ∧
    unaryInference (component 0 w) (component 0 (component 1 w))

def binaryTree (w : ℕ) : Prop :=
  w = fixedTriple (component 0 w) (component 1 w) (component 2 w) ∧
    binaryInference (component 0 w) (component 0 (component 1 w)) (component 0 (component 2 w))

private theorem unaryTree_primrec : PrimrecPred unaryTree := by
  have c (i : ℕ) := component_primrec.comp (Primrec.const i) Primrec.id
  exact (Primrec.eq.comp Primrec.id (pair_primrec.comp (c 0) (c 1))).and
    (unaryInference_primrec.comp (c 0) ((c 0).comp (c 1)))

private theorem binaryTree_primrec : PrimrecPred binaryTree := by
  have c (i : ℕ) := component_primrec.comp (Primrec.const i) Primrec.id
  have shape := tuple_primrec.comp (Primrec.list_cons.comp (c 0) (Primrec.list_cons.comp (c 1)
    (Primrec.list_cons.comp (c 2) (Primrec.const []))))
  exact (Primrec.eq.comp Primrec.id shape).and
    (binaryInference_primrec.comp ((c 0).pair (((c 0).comp (c 1)).pair ((c 0).comp (c 2)))))

def deductionStep (z w : ℕ) (table : List Bool) : Prop :=
  initialDeduction z w ∨ (unaryTree w ∧ trueEntry table (component 1 w)) ∨
    (binaryTree w ∧ trueEntry table (component 1 w) ∧ trueEntry table (component 2 w))

private theorem deductionStep_primrec : PrimrecPred (fun p : ℕ × (ℕ × List Bool) =>
    deductionStep p.1 p.2.1 p.2.2) := by
  have hw := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × List Bool))
  have hread (i : ℕ) := trueEntry_primrec.comp (Primrec.snd.comp Primrec.snd)
    (component_primrec.comp (Primrec.const i) hw)
  exact (initialDeduction_primrec.comp Primrec.fst hw).or
    (((unaryTree_primrec.comp hw).and (hread 1)).or ((binaryTree_primrec.comp hw).and ((hread 1).and (hread 2))))

def deductionTable (z : ℕ) : ℕ → List Bool
  | 0 => []
  | w+1 => deductionTable z w ++ [decide (deductionStep z w (deductionTable z w))]

def deduction (z w : ℕ) : Prop := deductionStep z w (deductionTable z w)

private theorem deductionTable_primrec : Primrec₂ deductionTable := by
  let step (z : ℕ) (a : ℕ × List Bool) := a.2 ++ [decide (deductionStep z a.1 a.2)]
  have hs : Primrec₂ step := (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd) deductionStep_primrec.decide).to₂
  refine (Primrec.nat_rec (Primrec.const []) hs).of_eq ?_
  intro z w
  induction w with
  | zero => rfl
  | succ w ih => simp [deductionTable,step,ih]

theorem deduction_primrec : PrimrecRel deduction :=
  deductionStep_primrec.comp (Primrec.fst.pair (Primrec.snd.pair deductionTable_primrec))

@[simp] theorem deductionTable_length (z w : ℕ) : (deductionTable z w).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [deductionTable,ih]

theorem previousDeduction_iff (z w a : ℕ) (ha : a < w) :
    trueEntry (deductionTable z w) a ↔ deduction z a := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases h : a < w
    · simpa [trueEntry,deductionTable,List.getElem?_append_left (l₁ := deductionTable z w)
        (by simpa using h)] using ih h
    · obtain rfl : a = w := by omega
      simp [trueEntry,deductionTable,deduction]

theorem unaryTree_smaller {w : ℕ} (h : unaryTree w) : component 1 w < w :=
  (constituent_lt [component 0 w,component 1 w] _ (by simp)).trans_eq h.1.symm

theorem binaryTree_smaller {w : ℕ} (h : binaryTree w) : component 1 w < w ∧ component 2 w < w :=
  ⟨(constituent_lt [component 0 w,component 1 w,component 2 w] _ (by simp)).trans_eq h.1.symm,
   (constituent_lt [component 0 w,component 1 w,component 2 w] _ (by simp)).trans_eq h.1.symm⟩

theorem deduction_iff (z w : ℕ) : deduction z w ↔ initialDeduction z w ∨
    (unaryTree w ∧ deduction z (component 1 w)) ∨
    (binaryTree w ∧ deduction z (component 1 w) ∧ deduction z (component 2 w)) :=
  or_congr Iff.rfl (or_congr (and_congr_right fun h => previousDeduction_iff _ _ _ (unaryTree_smaller h))
    (and_congr_right fun h => and_congr (previousDeduction_iff _ _ _ (binaryTree_smaller h).1)
      (previousDeduction_iff _ _ _ (binaryTree_smaller h).2)))

def successfulDeduction (z x w : ℕ) : Prop := deduction z w ∧ outputConclusion z x w

def leastDeduction (z x w : ℕ) : Prop :=
  successfulDeduction z x w ∧ ∀ t < w, ¬ successfulDeduction z x t

theorem successfulDeduction_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ => successfulDeduction p.1 p.2.1 p.2.2) :=
  (deduction_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).and outputConclusion_primrec

theorem leastDeduction_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ => leastDeduction p.1 p.2.1 p.2.2) :=
  successfulDeduction_primrec.and (forall_bounded_primrec (Primrec.snd.comp Primrec.snd)
    (successfulDeduction_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).not)

theorem leastDeduction_unique {z x r s : ℕ} (hr : leastDeduction z x r) (hs : leastDeduction z x s) : r=s := by
  rcases lt_trichotomy r s with h | h | h
  · exact (hs.2 r h hr.1).elim
  · exact h
  · exact (hr.2 s h hs.1).elim

theorem singleton_le_deduction (c : ℕ) (hc : 0 < c) (w : ℕ) :
    deduction (tuple [c]) w → tuple [c] ≤ w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hd
    rcases (deduction_iff _ _).mp hd with h0 | ⟨hu,hd⟩ | ⟨hb,hd,_⟩
    · obtain ⟨_,d,hm,hw⟩ := h0
      have he : entries (tuple [c]) = [c] := entries_literal [c] (by simp [hc])
      obtain rfl : d=c := by simpa [he] using hm
      exact hw.ge
    · exact (ih _ (unaryTree_smaller hu) hd).trans (unaryTree_smaller hu).le
    · exact (ih _ (binaryTree_smaller hb).1 hd).trans (binaryTree_smaller hb).1.le

/-- The original code of the singleton system is also the original code
of its initial deduction. Any other deduction contains it as a leaf. -/
theorem fact_leastDeduction (x y : ℕ) : leastDeduction (singletonFact x y) x (singletonFact x y) := by
  obtain ⟨hi, hc, _⟩ := initialFact x y
  refine ⟨⟨(deduction_iff _ _).mpr (Or.inl hi),hc⟩, ?_⟩
  intro q hq hs
  exact hq.not_ge (singleton_le_deduction (factEquation x y) (KleeneSystemCodes.primeTupleFrom_positive _ _) q hs.1)

def evaluation (z x y : ℕ) : Prop := ∃ w : ℕ, leastDeduction z x w ∧ rawOutput w = y

theorem fact_evaluation (x y v : ℕ) : evaluation (singletonFact x y) x v ↔ v=y := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [leastDeduction_unique hw (fact_leastDeduction x y),fact_output]
  · rintro rfl
    exact ⟨_,fact_leastDeduction x v,fact_output x v⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational
