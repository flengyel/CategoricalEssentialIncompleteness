/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneOriginalProgramPairing

/-! # The native parameter equation for a given program pairing

On input consisting of a program, a parameter and a remaining argument,
the adapter forms their specified input code and runs the program. Two
applications of the already constructed parameter operation give a
primitive-recursive index for this fixed adapter. Its equation holds
for every internal program and every valid input code.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace.Pairing
open EquationalParameters
local notation "G" => computationGraph

def uniqueCode (P : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “∀ a x p q, !P.val p a x → !P.val q a x → p=q”

def adapterProgram (P : 𝚺₁.Semisentence 3) : ℕ := program (adapterFormula P G)

def parameterGraph (P : 𝚺₁.Semisentence 3) := twice nativeGraph (adapterProgram P)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem unique_at (P : 𝚺₁.Semisentence 3) (hu : 𝗣𝗔 ⊢ uniqueCode P)
    {a x p q : M} (hp : P.val.Evalb ![p,a,x]) (hq : P.val.Evalb ![q,a,x]) : p=q := by
  have mh := consequence_iff.mp (Theory.Proof.sound hu) M inferInstance
  have unique : ∀ a x p q : M, P.val.Evalb ![p,a,x] → P.val.Evalb ![q,a,x] → p=q := by
    simpa [models_iff,uniqueCode] using mh
  exact unique a x p q hp hq

private theorem run_adapter (P : 𝚺₁.Semisentence 3) (e a x y : M) :
    (adapterFormula P G).val.Evalb ![⟪e,⟪a,x⟫⟫,y] ↔ ∃ p : M, P.val.Evalb ![p,a,x] ∧ (G).val.Evalb ![e,p,y] := by
  simp [adapterFormula]

def parameter (P : 𝚺₁.Semisentence 3) (e a : M) : M :=
  nativeParameter (nativeParameter (adapterProgram P:M) e) a

theorem parameter_graph (P : 𝚺₁.Semisentence 3) (j e a : M) :
    (parameterGraph P).val.Evalb ![j,e,a] ↔ j=parameter P e a := by
  simp [parameterGraph,twice,nativeGraph_eval,parameter,numeral_eq_natCast_app]

end Models

private theorem adapter_functional (P : 𝚺₁.Semisentence 3) (hu : 𝗣𝗔 ⊢ uniqueCode P) :
    𝗣𝗔 ⊢ functionalSentence (adapterFormula P G) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro w y z hy hz
  obtain ⟨e,v,rfl⟩ : ∃ e v : M, w=⟪e,v⟫ := ⟨_,_,(pair_unpair w).symm⟩
  obtain ⟨a,x,rfl⟩ : ∃ a x : M, v=⟪a,x⟫ := ⟨_,_,(pair_unpair v).symm⟩
  obtain ⟨p,hp,hy'⟩ := (run_adapter P e a x y).mp hy
  obtain ⟨q,hq,hz'⟩ := (run_adapter P e a x z).mp hz
  obtain rfl := unique_at P hu hp hq
  exact computation_functional hy' hz'

theorem parameter_primrec (P : 𝚺₁.Semisentence 3) : Primrec₂ (parameter P (M:=ℕ)) := by
  have h : Primrec (fun q : ℕ × ℕ => nativeParameter (nativeParameter (adapterProgram P) q.1) q.2) :=
    native_primrec.comp (native_primrec.comp (Primrec.const _) Primrec.fst) Primrec.snd
  exact h.of_eq fun q => by simp only [parameter,natCast_nat]

theorem at_parameter (P : 𝚺₁.Semisentence 3) (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P)
    (hu : 𝗣𝗔 ⊢ uniqueCode P) {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (e a x y p : M) (code : P.val.Evalb ![p,a,x]) :
    (family P).val.Evalb ![parameter P e a,x,y] ↔ (family P).val.Evalb ![e,p,y] := by
  rw [family_at P hp,family_at P hp,parameter,native_eval,native_eval]
  rw [adapterProgram,program_eval _ (adapter_functional P hu),run_adapter]
  exact ⟨fun ⟨q,hq,hy⟩ => (unique_at P hu hq code) ▸ hy,fun hy => ⟨p,code,hy⟩⟩

theorem parameter_PA (P : 𝚺₁.Semisentence 3) (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P)
    (hu : 𝗣𝗔 ⊢ uniqueCode P) :
    𝗣𝗔 ⊢ KleeneComputation.parameterSentence (family P) P (parameterGraph P) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have total (e a : M) : ∃ j : M, j=parameter P e a := ⟨_,rfl⟩
  have spec (e a j p x y : M) (hj : j=parameter P e a) (code : P.val.Evalb ![p,a,x]) :
      (family P).val.Evalb ![j,x,y] ↔ (family P).val.Evalb ![e,p,y] :=
    hj.symm ▸ at_parameter P hp hu e a x y p code
  simpa [models_iff,KleeneComputation.parameterSentence,parameter_graph] using And.intro total spec

theorem native_unique : 𝗣𝗔 ⊢ uniqueCode CertificateParameters.nativePair := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,uniqueCode,CertificateParameters.nativePair]

theorem exponential_unique : 𝗣𝗔 ⊢ uniqueCode ExponentialPairing.graph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,uniqueCode]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace.Pairing
