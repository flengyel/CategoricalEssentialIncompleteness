/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedTermRules

/-! # A bounded recognition table for Kleene's original term number

Every proper term argument is an exponent of a prime in the term code.
Its number is consequently at most the binary logarithm of the parent.
A single bounded set records the truth of term formation below that limit.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedTerm

def grammar (V F : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 1 :=
  let R := rule V F
  .mkSigma “z. ∃ l<z+1, !logDef.val l z ∧ ∃ C<2*(z+1),
    (∀ i<l+1, i∈C ↔ !R.val i C) ∧ !R.val z C”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance boundedTermTableSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem rule_monotone {S T : Set M} {z : M}
    (h : ∀ u<z, u≤log z → u∈S → u∈T) : termRule S z → termRule T z := by
  rintro (nullary | hvar | ⟨canon,step⟩)
  · exact .inl nullary
  · exact .inr (.inl hvar)
  · have pos := (prefix_pos z _).trans_eq canon
    refine .inr (.inr ⟨canon,?_⟩)
    rcases step with ⟨len,head,hu,hs⟩ | ⟨len,head,args⟩
    · exact .inl ⟨len,head,hu,h _ hu (BoundedDeductionTable.coordinate_le_log pos 1) hs⟩
    · refine .inr ⟨len,head,?_⟩
      intro i hi
      rcases args i hi with zero | ⟨hu,hs⟩
      · exact .inl zero
      · exact .inr ⟨hu,h _ hu (BoundedDeductionTable.coordinate_le_log pos i) hs⟩

private theorem row_iff (z C : M) (h : ∀ u<z, u≤log z → (u∈C ↔ term u)) :
    termRule {i | i∈C} z ↔ term z := by
  rw [term_iff z]
  exact ⟨rule_monotone (fun u hu hl => (h u hu hl).mp),
    rule_monotone (fun u hu hl => (h u hu hl).mpr)⟩

def rows (l C : M) : Prop := ∀ i≤l, i∈C ↔ termRule {u | u∈C} i

private theorem rows_agree {l C : M} (h : rows l C) (i : M) :
    i≤l → (i∈C ↔ term i) := by
  induction i using ISigma1.sigma1_order_induction
  · let A : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
    let B : 𝚷₁.Semiformula M 1 := termGraph.pi.rew Rew.emb
    refine ⟨.mkSigma “i. i≤&l → ((i∈&C → !A.val i) ∧ (!B.val i → i∈&C))”,?_⟩
    intro v
    obtain ⟨i,rfl⟩ : ∃ i : M, v=![i] := ⟨v 0,by funext j; fin_cases j; rfl⟩
    simp [A,B,iff_iff_implies_and_implies]
  case ind i ih =>
    intro hi
    exact (h i hi).trans (row_iff i C (fun u hu _ => ih u hu (hu.le.trans hi)))

theorem term_iff_table (z : M) :
    term z ↔ ∃ C<2*(z+1), rows (log z) C ∧ termRule {u | u∈C} z := by
  constructor
  · intro hz
    let A : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
    have hd : 𝚺₁-Predicate (term : M → Prop) := by
      refine ⟨.mkSigma “i. !A.val i”,?_⟩
      intro v
      obtain ⟨i,rfl⟩ : ∃ i : M, v=![i] := ⟨v 0,by funext j; fin_cases j; rfl⟩
      simp [A]
    obtain ⟨C,hsize,hbits⟩ := finset_comprehension₁ hd (log z+1)
    have bit (i : M) (hi : i≤log z) : i∈C ↔ term i :=
      hbits i (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr hi)
    have bound : Exp.exp (log z+1) ≤ 2*(z+1) := by
      rw [exp_succ]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases zero : z=0
      · simp [zero]
      · exact (exp_log_le_self (pos_iff_ne_zero.mpr zero)).trans (by simp)
    refine ⟨C,hsize.trans_le bound,?_,(row_iff z C (fun u _ hu => bit u hu)).mpr hz⟩
    intro i hi
    exact (bit i hi).trans (row_iff i C (fun u hu _ => bit u (hu.le.trans hi))).symm
  · rintro ⟨C,_,ht,hr⟩
    exact (row_iff z C (fun u _ hu => rows_agree ht u hu)).mp hr

theorem grammar_eval {V F : 𝚺₀.Semisentence 1} (hV : ∀ z : M, V.val.Evalb ![z] ↔ letter 25 z)
    (hF : ∀ z : M, F.val.Evalb ![z] ↔ letter 29 z) (z : M) :
    (grammar V F).val.Evalb ![z] ↔ term z := by
  simpa [grammar,rows,rule_eval hV hF,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,log_le_self] using
    (term_iff_table z).symm

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedTerm
