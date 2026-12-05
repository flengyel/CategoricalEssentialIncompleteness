/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSingletonSystemPA
public import CategoricalEssentialIncompleteness.V46KleeneSubstitutionTablePA

/-! # Singleton systems of equations and substitution in Kleene's Df7 -/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic (power)

section
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (c d : M) : isInitial (power 2 c) (power 2 d) ↔ equationOK c ∧ d = c :=
  isInitial_singleton c d

example (d : M) : ¬ memberAt (power 2 (0 : M)) d := by
  intro h
  exact (_root_.lt_irrefl (0 : M)) (equationOK_pos ((memberAt_power 0 d).mp h).1)

example {c : M} (hc : 0 < c) : finalEquation (power 2 c) = c := finalEquation_power hc

example (x t e i : M) (he : 0 < e) :
    nth (valueTable x t e) (coordinate i e) = substitutionValue x t (coordinate i e) :=
  substituted_operand x t e i he

example (x t e : M) : len (valueTable x t e) = e := valueTable_length x t e

example (y e x t : M) :
    substitutionValueGraph.val.Evalb ![y,e,x,t] ↔ y = substitutionValue x t e :=
  substitutionValueGraph_eval y e x t

end

example (e x t : ℕ) : substitutionValue x t e = substitute x t e := substitutionValue_nat x t e
example : 𝗣𝗔 ⊢ substitutionTotal substitutionValueGraph := substitutionTotal_PA
example : 𝗣𝗔 ⊢ singletonLaws := singleton_PA

#print axioms coordinate_succ_power
#print axioms isInitial_singleton
#print axioms singleton_PA
#print axioms substitutionValue_self
#print axioms substitutionValue_atom
#print axioms substitutionValue_compound
#print axioms substituted_operand
#print axioms valueTable_length
#print axioms substitutionValue_nat
#print axioms substitutionTotal_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
