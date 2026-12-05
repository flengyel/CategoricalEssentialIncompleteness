/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionInstance

/-! # Types for the bounded Df7 and Df8 formulas -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open BoundedSubstitution

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (V T E : 𝚺₀.Semisentence 1)

example : 𝚺₀.Semisentence 4 := df7 V T E
example : 𝚺₀.Semisentence 2 := df8 V T E

example (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i)
    (hT : ∀ i : M, T.val.Evalb ![i] ↔ term i)
    (hE : ∀ i : M, E.val.Evalb ![i] ↔ equationOK i) (d e t x : M) :
    (df7 V T E).val.Evalb ![d,e,t,x] ↔
      term t ∧ letter 25 x ∧ (term e ∨ equationOK e) ∧ d=substitutionValue x t e :=
  df7_eval hV hT hE d e t x

example (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i)
    (hT : ∀ i : M, T.val.Evalb ![i] ↔ term i)
    (hE : ∀ i : M, E.val.Evalb ![i] ↔ equationOK i) (e x : M) :
    (df8 V T E).val.Evalb ![e,x] ↔
      letter 25 x ∧ (term e ∨ equationOK e) ∧ substitutionValue x 23 e≠e :=
  df8_eval hV hT hE e x

example : 𝗣𝗔 ⊢ BoundedSubstitution.comparison V T E := comparison_PA V T E

example (d e t x : M) : BoundedSubstitution.substitutionTest.val.Evalb ![d,e,t,x] ↔
    term t ∧ letter 25 x ∧ (term e ∨ equationOK e) ∧ d=substitutionValue x t e :=
  substitutionTest_eval d e t x

example (z : M) : BoundedTerm.canonicalTest.val.Evalb ![z] ↔ primeProduct z (length z)=z :=
  BoundedTerm.canonical_eval z

example (e x : M) : BoundedSubstitution.occurrenceTest.val.Evalb ![e,x] ↔
    letter 25 x ∧ (term e ∨ equationOK e) ∧ substitutionValue x 23 e≠e :=
  occurrenceTest_eval e x

example : 𝗣𝗔 ⊢ BoundedSubstitution.instanceLaws := substitution_PA

#print axioms marked_insert
#print axioms masks_bound
#print axioms path_sound
#print axioms path_complete
#print axioms discrepancy
#print axioms df7_eval
#print axioms df8_eval
#print axioms comparison_PA
#print axioms BoundedTerm.grammar_PA
#print axioms substitution_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
