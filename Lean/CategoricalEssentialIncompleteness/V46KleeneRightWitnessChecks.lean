/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneRightWitnessDeductionPA
public import CategoricalEssentialIncompleteness.V46KleeneRightWitnessNumbersPA

/-! # The standard number and positive deduction for a witness equation -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
open KleeneEquational.Arithmetic FunctionTerms

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (d g h c : ℕ) : system (d:M) (standard g h c)=(systemIndex d g h c:M) := system_cast d g h c

example (g h c : ℕ) : Primrec (fun d => systemIndex d g h c) := systemIndex_primrec g h c

example (d g h c : ℕ) (hd : systemOK (d:M)) (i x y w : M)
    (hw : provesNumber (d:M) (equationNumber
      (checkCall (standard g h c) (numeralValue i) (numeralValue x) (numeralValue y) (numeralValue w))
      (numeralValue 1))) :
    provesNumber (systemIndex d g h c:M) (equationNumber
      (chiefCall (standard g h c) (numeralValue i) (numeralValue x)) (numeralValue y)) := by
  rw [←system_cast d g h c]
  exact successful_deduction (standard g h c) hd i x y w hw

#print axioms FunctionTerms.substitution_app
#print axioms FunctionTerms.proves_instances
#print axioms FunctionTerms.derives_mono
#print axioms principal_instance
#print axioms guard_instance
#print axioms successful_deduction
#print axioms system_cast

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
