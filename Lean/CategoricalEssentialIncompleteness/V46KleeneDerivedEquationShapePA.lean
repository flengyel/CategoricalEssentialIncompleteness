/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationTuplePA
public import CategoricalEssentialIncompleteness.V46KleeneDeductionFixedPointPA

/-! # The equation constructor at the root of a deduction

The abbreviated numerical clause of Df13 reads the two sides of the
derived equation. Df6 supplies its constructor at a leaf. Df9 preserves
the length and the equality symbol by Df7, and Df10 explicitly constructs
the new equation. These facts determine the equation number at every
internal deduction root.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance derivedShapeISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem isInitial_root_equation {z w : M} (h : isInitial z w) : equationOK (coordinate 0 w) := by
  obtain ⟨hz,i,hi,hc⟩ := h.1
  rw [hc]
  exact hz.2.2 i hi

theorem initial_of_derives {z w : M} (hw : derives z w) : ∃ q, isInitial z q := by
  let D : 𝚺₁.Semiformula M 2 := deductionTest.sigma.rew Rew.emb
  have hd : 𝚺₁-Predicate (fun q : M => derives z q) := ⟨.mkSigma “q. !D.val q &z”,by intro v; simp [D]⟩
  obtain ⟨q,hq,hmin⟩ := InductionOnHierarchy.least_number 𝚺 1 hd (x := w) hw
  rcases (derives_iff z q).mp hq with h | ⟨hu,hs⟩ | ⟨hb,hs,_⟩
  · exact ⟨q,h⟩
  · exact (hmin _ (coordinate_lt (unaryNode_pos hu) 1) hs).elim
  · exact (hmin _ (coordinate_lt (binaryNode_pos hb) 1) hs).elim

theorem derives_system {z w : M} (hw : derives z w) : systemOK z := by
  obtain ⟨q,hq⟩ := initial_of_derives hw
  exact hq.1.1

theorem substituted_equationNumber {c d t x : M} (hd : equationOK d) (hs : substitutes c d t x) :
    equationNumber (coordinate 1 c) (coordinate 2 c)=c := by
  have hhead : coordinate 0 d=15 :=
    (congrArg (coordinate 0) hd.1.symm).trans (equation_head _ _)
  have hlen : length d=3 :=
    (congrArg length hd.1.symm).trans (equation_length (term_pos hd.2.1) (term_pos hd.2.2))
  have hcanon : primeProduct d (length d)=d := by
    rw [hlen]
    exact (primeProduct_three hhead).trans hd.1
  have hc : compoundInput d := ⟨.inr hd,by rw [hlen]; norm_num,hcanon,by rw [hhead]; norm_num⟩
  obtain ⟨hcl,hch,hargs⟩ := (substitutes_compound_iff c d t x hs.1 hs.2.1 hc).mp hs
  have h15 := hch.trans hhead
  have h3 := hcl.trans hlen
  have hpos : 0<c := (substitutionValue_pos x t d (term_pos hs.1)).trans_eq hs.2.2.2.symm
  have hfull : primeProduct c (length c)=c := by
    apply primeProduct_full hpos
    intro i hi
    by_cases h0 : i=0
    · subst i
      rw [h15]
      norm_num
    · rw [hargs i (hi.trans_eq hcl) h0]
      exact (substitutionValue_pos x t _ (term_pos hs.1)).ne'
  exact (primeProduct_three h15).symm.trans ((congrArg (primeProduct c) h3.symm).trans hfull)

theorem derives_equationNumber {z w : M} (hw : derives z w) :
    equationNumber (coordinate 1 (coordinate 0 w)) (coordinate 2 (coordinate 0 w))=coordinate 0 w := by
  rcases (derives_iff z w).mp hw with hi | ⟨hu,_⟩ | ⟨hb,_,_⟩
  · exact (isInitial_root_equation hi).1
  · obtain ⟨hd,_,_,_,_,_,_,hs⟩ := hu.2
    exact substituted_equationNumber hd hs
  · have he := hb.2.2.2.1
    have hl := (congrArg (coordinate 1) he).trans (equation_left _ _)
    exact (congrArg (fun l => equationNumber l (coordinate 2 (coordinate 0 w))) hl).trans he.symm

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
