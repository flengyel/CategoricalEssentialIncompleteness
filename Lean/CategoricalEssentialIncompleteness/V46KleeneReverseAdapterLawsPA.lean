/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneReverseAdapterSoundnessPA
public import CategoricalEssentialIncompleteness.V46KleeneReverseCompilerConsequences

/-! # The reverse translation laws from a fixed equational checker

The ordinary checker code has a finite list of equations. Two properties
of that program supply the input for the PA proof: it derives the positive
instances of the bounded certificate test, and its equations are valid
under a finite arithmetic interpretation extending the witness gate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
namespace GuardInterpretation
open FiniteSignature KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance checkerSystemISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

/-- A valid ordinary system remains valid at its numeral in every PA model. -/
theorem system_of_standard (b : ℕ) (hb : isSystem b) : systemOK (b:M) := by
  have hs := (system_sigma b).mpr ((systemOK_nat b).mpr hb)
  have h := bold_sigma_one_completeness' (M := M) systemTest.sigma.sigma_prop hs
  rw [numeral_eq_natCast] at h
  have he : Nat.cast ∘ (![b] : Fin 1 → ℕ) = ![(b:M)] := by
    funext j
    fin_cases j
    rfl
  exact (system_sigma (b:M)).mp (he ▸ h)

/-- The obligations for the original checker in a single PA model. The
positive condition concerns its deductions. The semantic condition concerns
each of its axioms under all object-language variable assignments. -/
def checkerProperties (b p g c f : ℕ) (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  RightWitness.positiveChecker (b:M) (RightWitness.standard p g c) ∧
  ∀ i d : M, ∃ helpers : List (Meaning M), ∀ q : M, memberAt (b:M) q →
    satisfies (interpretation (adapterSignature p g c f d i helpers)) q

end Models

/-- For this literal ordinary program constructor, a PA proof of the
reverse graph laws follows from the concrete checker properties. -/
theorem reverseLaws_of_checker (b p g c f : ℕ) (hb : isSystem b) (hgc : g≠c)
    (hc : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], checkerProperties b p g c f M) :
    𝗣𝗔 ⊢ ReverseTranslation.reverseLaws (RightWitness.adapterIndexGraph b p g c f) := by
  classical
  apply complete.{0} 𝗣𝗔
  intro M _ _
  obtain ⟨hpos,hsat⟩ := hc M
  have hs := system_of_standard (M := M) b hb
  have ht : ∀ i : M, ∃! j : M, (RightWitness.adapterIndexGraph b p g c f).val.Evalb ![j,i] := by
    intro i
    refine ⟨_,(RightWitness.adapterIndexGraph_eval b p g c f _ i).mpr rfl,?_⟩
    intro j hj
    exact (RightWitness.adapterIndexGraph_eval b p g c f j i).mp hj
  have hv : ∀ i j x y : M, (RightWitness.adapterIndexGraph b p g c f).val.Evalb ![j,i] →
      (computationGraph.val.Evalb ![j,x,y] ↔ UniformTrace.graph.val.Evalb ![i,x,y]) := by
    intro i j x y hj
    choose helpers hhelpers using hsat i
    exact native_adapter_index_iff b p g c f hgc hs hpos helpers hhelpers hj
  simpa [models_iff,ReverseTranslation.reverseLaws] using And.intro ht hv

end GuardInterpretation
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
