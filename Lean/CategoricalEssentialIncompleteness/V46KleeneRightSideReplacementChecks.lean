/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneRightSideReplacement

/-! # Applications of Kleene's second rule to a marked or whole right side -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46.KleeneEquational
open Arithmetic PrimeCoordinates PrimeCoordinates.RightSideReplacement
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example {z p q c u : M} (hp : derives z p) (hq : derives z q)
    (he : numericalEq (coordinate 0 q)) (hd : closedEq (coordinate 0 p))
    (hc : c=equationNumber (coordinate 1 (coordinate 0 p)) (coordinate 2 c))
    (hu : term u) (ho : occurs u 25)
    (hs : substitutionValue 25 (coordinate 1 (coordinate 0 q)) u=coordinate 2 (coordinate 0 p))
    (ht : substitutionValue 25 (coordinate 2 (coordinate 0 q)) u=coordinate 2 c) :
    derives z (deductionNumber c p q) :=
  derive_binary hp hq ((binaryStep_iff _ _ _).mpr ⟨he,hd,hc,u,hu,ho,hs,ht⟩)

example : 𝗣𝗔 ⊢ boundSentence termGraph substitutionValueGraph := bound_PA

#print axioms primeProduct_le
#print axioms term_le_substitution
#print axioms context_lt_premise
#print axioms binaryStep_iff
#print axioms derive_binary
#print axioms replace_whole_right
#print axioms bound_PA
