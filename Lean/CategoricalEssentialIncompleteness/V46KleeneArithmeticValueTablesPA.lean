/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneInterpretationSoundnessPA

/-! # Arithmetic recursion on tables of term values

A table of length n contains the values of codes below n. The value of code
n may use the whole existing table. Each arithmetic step relation has its
full formula, with model parameters, and a total value. A coded run lists
the successive tables; full PA induction proves existence and uniqueness
even when the step relation is above the first level of the arithmetic
hierarchy.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
namespace ValueTables

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance tableISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

/-- A single output from the assignment, raw syntax code, and preceding table. -/
structure Step (M : Type) [ORingStructure M] where
  run : M → M → M → M
  graph : ArithmeticSemiformula M 4
  defined : ∀ o s n b : M, graph.Eval ![o,s,n,b] id ↔ o=run s n b

def trace (S : Step M) (s n h : M) : Prop :=
  len h=n+1 ∧ nth h 0=0 ∧
  ∀ i<n, nth h (i+1)=concat (nth h i) (S.run s i (nth h i))

def traceFormula (S : Step M) : ArithmeticSemiformula M 3 :=
  let L : 𝚺₁.Semiformula M 2 := lenDef.rew Rew.emb
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  let C : 𝚺₁.Semiformula M 3 := concatDef.rew Rew.emb
  let F := S.graph
  “s n h. !L.val (n+1) h ∧ !N.val 0 h 0 ∧ ∀ i<n,
    ∃ b y t, !N.val b h i ∧ !F y s i b ∧ !C.val t b y ∧ !N.val t h (i+1)”

theorem traceFormula_eval (S : Step M) (s n h : M) :
    (traceFormula S).Eval ![s,n,h] id ↔ trace S s n h := by
  simp [traceFormula,trace,S.defined,eq_comm]

theorem trace_exists (S : Step M) (s n : M) : ∃ h, trace S s n h := by
  let R := traceFormula S
  let A : ArithmeticSemiformula M 1 := “n. ∃ h, !R &s n h”
  have hA (j : M) : A.Eval ![j] id ↔ ∃ h, trace S s j h := by
    simp [A,R,traceFormula_eval]
  apply formula_induction A hA _ _ n
  · refine ⟨adjoin 0 0, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  · rintro k ⟨h,hl,h0,ht⟩
    let old := nth h k
    let v := concat old (S.run s k old)
    refine ⟨concat h v, by rw [len_concat,hl], ?_, ?_⟩
    · rw [concat_nth_lt _ _ (by rw [hl]; simp),h0]
    · intro i hi
      have hik := FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hi
      rcases hik.lt_or_eq with hik | rfl
      · have hi' : i<len h := hi.trans_eq hl.symm
        have his : i+1<len h := by rw [hl]; exact add_lt_add_left hik 1
        rw [concat_nth_lt _ _ his,concat_nth_lt _ _ hi',ht i hik]
      · rw [concat_nth_len' h v hl,concat_nth_lt h v (by rw [hl]; simp)]

theorem trace_agrees (S : Step M) {s n k h g : M} (hh : trace S s n h) (hg : trace S s k g)
    (j : M) : j≤n → j≤k → nth h j=nth g j := by
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  let A : ArithmeticSemiformula M 1 := “j. j≤&n → j≤&k → ∃ o, !N.val o &h j ∧ !N.val o &g j”
  have hA (i : M) : A.Eval ![i] id ↔ (i≤n → i≤k → nth h i=nth g i) := by
    simp [A,N]
  apply formula_induction A hA _ _ j
  · intro _ _; exact hh.2.1.trans hg.2.1.symm
  · intro i ih hin hik
    have hi := FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mp hin
    have hk := FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mp hik
    rw [hh.2.2 i hi,hg.2.2 i hk,ih hi.le hk.le]

def table (S : Step M) (s n : M) : M := nth (Classical.choose (trace_exists S s n)) n

theorem table_from_trace (S : Step M) {s n h : M} (hh : trace S s n h) : nth h n=table S s n :=
  trace_agrees S hh (Classical.choose_spec (trace_exists S s n)) n (le_refl _) (le_refl _)

def tableFormula (S : Step M) : ArithmeticSemiformula M 3 :=
  let R := traceFormula S
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  “b s n. ∃ h, !R s n h ∧ !N.val b h n”

theorem tableFormula_eval (S : Step M) (b s n : M) :
    (tableFormula S).Eval ![b,s,n] id ↔ b=table S s n := by
  have he : (tableFormula S).Eval ![b,s,n] id ↔ ∃ h, trace S s n h ∧ b=nth h n := by
    simp [tableFormula,traceFormula_eval]
  rw [he]
  constructor
  · rintro ⟨h,hh,he⟩; exact he.trans (table_from_trace S hh)
  · rintro rfl
    exact ⟨_,Classical.choose_spec (trace_exists S s n),rfl⟩

theorem table_zero (S : Step M) (s : M) : table S s 0=0 :=
  (Classical.choose_spec (trace_exists S s 0)).2.1

theorem table_succ (S : Step M) (s n : M) :
    table S s (n+1)=concat (table S s n) (S.run s n (table S s n)) := by
  let h := Classical.choose (trace_exists S s (n+1))
  have hh : trace S s (n+1) h := Classical.choose_spec _
  have hg := Classical.choose_spec (trace_exists S s n)
  have hn : nth h n=table S s n :=
    trace_agrees S hh hg n (by simp) (le_refl _)
  change nth h (n+1)=_
  rw [hh.2.2 n (by simp),hn]

theorem table_length (S : Step M) (s n : M) : len (table S s n)=n := by
  let B := tableFormula S
  let L : 𝚺₁.Semiformula M 2 := lenDef.rew Rew.emb
  let A : ArithmeticSemiformula M 1 := “n. ∃ b, !B b &s n ∧ !L.val n b”
  have hA (k : M) : A.Eval ![k] id ↔ len (table S s k)=k := by
    simp [A,B,L,tableFormula_eval,eq_comm]
  apply formula_induction A hA _ _ n
  · rw [table_zero]; simp
  · intro k ih; rw [table_succ,len_concat,ih]

def value (S : Step M) (s n : M) : M := S.run s n (table S s n)

def valueFormula (S : Step M) : ArithmeticSemiformula M 3 :=
  let B := tableFormula S
  let F := S.graph
  “o s n. ∃ b, !B b s n ∧ !F o s n b”

theorem valueFormula_eval (S : Step M) (o s n : M) :
    (valueFormula S).Eval ![o,s,n] id ↔ o=value S s n := by
  simp [valueFormula,tableFormula_eval,S.defined,value]

theorem entry_value (S : Step M) (s i n : M) : i<n → nth (table S s n) i=value S s i := by
  let B := tableFormula S
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  let A : ArithmeticSemiformula M 1 := “n. &i<n → ∃ b, !B b &s n ∧ !N.val &(value S s i) b &i”
  have hA (k : M) : A.Eval ![k] id ↔ (i<k → nth (table S s k) i=value S s i) := by
    simp [A,B,N,tableFormula_eval,eq_comm]
  apply formula_induction A hA _ _ n
  · simp
  · intro k ih hik
    rcases (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hik).lt_or_eq with h | rfl
    · rw [table_succ,concat_nth_lt _ _ (h.trans_eq (table_length S s k).symm),ih h]
    · rw [table_succ,concat_nth_len' _ _ (table_length S s i)]
      rfl

end ValueTables
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
