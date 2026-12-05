/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneReverseAdapterLawsPA

/-! # Substitution, raw deductions and the conditional PA reverse translation -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
open FiniteSignature GuardInterpretation KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (fs : List (Meaning M)) (s v t u : M) (hv : letter 25 v) (ht : term t) (hu : term u) :
    (interpretation fs).value s (substitutionValue v t u) =
      (interpretation fs).value (override s v ((interpretation fs).value s t)) u :=
  substitution_value (interpretation fs) s v t hv ht u hu

example (fs : List (Meaning M)) (z w : M) (h : ∀ q : M, memberAt z q → satisfies (interpretation fs) q)
    (hw : derives z w) : satisfies (interpretation fs) (coordinate 0 w) :=
  finite_deduction_sound fs z h w hw

example (p g c f : ℕ) (hgc : g≠c) (b d i x y w : M) (hb : systemOK b)
    (hs : List (Meaning M)) (hbase : ∀ q : M, memberAt b q →
      satisfies (interpretation (adapterSignature p g c f d i hs)) q)
    (hw : accepted (RightWitness.adapterSystem b (RightWitness.standard p g c) (functionLetter f:M) i) x w)
    (hy : rawOutputGraph.val.Evalb ![w,y]) : WitnessGuard.value.Evalb ![y,d,i,x] :=
  accepted_adapter_value p g c f d i hs hgc hb hbase hw hy

example (b p g c f : ℕ) (hb : isSystem b) (hgc : g≠c)
    (hc : ∀ (N : Type) [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔], checkerProperties b p g c f N) :
    𝗣𝗔 ⊢ ReverseTranslation.reverseLaws (RightWitness.adapterIndexGraph b p g c f) :=
  reverseLaws_of_checker b p g c f hb hgc hc

#print axioms ValueTables.entry_value
#print axioms FiniteSignature.interpretation
#print axioms substitution_value
#print axioms unary_sound
#print axioms binary_sound
#print axioms finite_deduction_sound
#print axioms principal_schema_satisfied
#print axioms guard_schema_satisfied
#print axioms adapter_schema_satisfied
#print axioms accepted_adapter_value
#print axioms history_of_native_adapter
#print axioms native_adapter_index_iff
#print axioms standard_adapter_index_iff
#print axioms reverseLaws_of_checker

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
