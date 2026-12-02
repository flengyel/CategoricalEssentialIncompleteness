/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneAppendEquationPA
public import CategoricalEssentialIncompleteness.V46KleeneGroundDeductionsPA

/-! # Two ground equations with the same left side

The native computation graph of this two-equation system is defined only
at the listed input. If the right sides disagree, the smaller numeral
value is the output of the least deduction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance twoFactsISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def twoFacts (b r s : M) : M := unaryApplicationNumber (equation b r) (equation b s)

theorem twoFacts_append (b r s : M) : twoFacts b r s=appendField (program b r) (equation b s) := by
  rw [appendField,program,length_power (equationOK_pos (equation_well_formed b r)),primeAt_one]
  rfl

theorem twoFacts_system (b r s : M) : systemOK (twoFacts b r s) := by
  rw [twoFacts_append]
  exact systemOK_appendField ((systemOK_power (equationNumber_pos _ _)).mpr (equation_well_formed b r))
    (equation_well_formed b s)

theorem twoFacts_members (b r s c : M) :
    memberAt (twoFacts b r s) c ↔ c=equation b r ∨ c=equation b s := by
  have hz : systemOK (program b r) :=
    (systemOK_power (equationOK_pos (equation_well_formed b r))).mpr (equation_well_formed b r)
  rw [twoFacts_append,memberAt_appendField hz (equation_well_formed b s),program,memberAt_power]
  exact or_congr (and_iff_right (equation_well_formed b r)) Iff.rfl

theorem graph_iff_single_fact (b r x y : M) :
    computationGraph.val.Evalb ![program b r,x,y] ↔ x=b ∧ y=r := by
  have hg : groundRows (program b r) := by
    intro c hc
    exact ⟨b,r,((memberAt_power _ _).mp hc).2⟩
  rw [graph_iff_least_row hg]
  constructor
  · exact fun h => equation_injective ((memberAt_power _ _).mp h.1).2
  · rintro ⟨rfl,rfl⟩
    refine ⟨(memberAt_power _ _).mpr ⟨equation_well_formed _ _,rfl⟩,?_⟩
    intro u hu
    exact (equation_injective ((memberAt_power _ _).mp hu).2).2.symm.le

theorem graph_iff_two_facts (b r s x y : M) :
    computationGraph.val.Evalb ![twoFacts b r s,x,y] ↔ x=b ∧ y=min r s := by
  have hg : groundRows (twoFacts b r s) := by
    intro c hc
    exact ((twoFacts_members _ _ _ _).mp hc).elim (fun h => ⟨b,r,h⟩) (fun h => ⟨b,s,h⟩)
  have hm (x y : M) : memberAt (twoFacts b r s) (equation x y) ↔ x=b ∧ (y=r ∨ y=s) := by
    rw [twoFacts_members]
    constructor
    · rintro (h | h)
      · exact ⟨(equation_injective h).1,.inl (equation_injective h).2⟩
      · exact ⟨(equation_injective h).1,.inr (equation_injective h).2⟩
    · rintro ⟨rfl,h | h⟩
      · exact .inl (congrArg (equation _) h)
      · exact .inr (congrArg (equation _) h)
  rw [graph_iff_least_row hg]
  constructor
  · rintro ⟨hy,hmin⟩
    obtain ⟨hb,hr | hs⟩ := (hm x y).mp hy
    · exact ⟨hb,le_antisymm (le_min (hmin r ((hm x r).mpr ⟨hb,.inl rfl⟩))
        (hmin s ((hm x s).mpr ⟨hb,.inr rfl⟩))) (hr ▸ min_le_left _ _)⟩
    · exact ⟨hb,le_antisymm (le_min (hmin r ((hm x r).mpr ⟨hb,.inl rfl⟩))
        (hmin s ((hm x s).mpr ⟨hb,.inr rfl⟩))) (hs ▸ min_le_right _ _)⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨(hm _ _).mpr ⟨rfl,?_⟩,?_⟩
    · rcases le_total r s with h | h
      · exact .inl (min_eq_left h)
      · exact .inr (min_eq_right h)
    · intro u hu
      obtain h | h := ((hm _ _).mp hu).2
      · exact h ▸ min_le_left _ _
      · exact h ▸ min_le_right _ _

theorem graph_empty_zero (x y : M) : ¬computationGraph.val.Evalb ![0,x,y] := by
  apply graph_empty_of_malformed
  intro hz
  have h := hz.2.1
  rw [length,count_zero] at h
  exact (_root_.lt_irrefl _ h)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
