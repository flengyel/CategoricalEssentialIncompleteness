/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneTwoFactsPA
public import CategoricalEssentialIncompleteness.V46ExponentialProjections

/-! # A native parameter function on two ground facts and malformed codes

The function reads the input and both outputs directly from its program
number. If the two rows share an input whose first component is the given
parameter, it returns a singleton system at the second component. The
singleton has the output selected by the original least deduction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance groundParameterISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def readInput (z : M) : M := Rules.inverseValue (coordinate 1 (coordinate 1 (coordinate 0 z)))

def readOutput (i z : M) : M := Rules.inverseValue (coordinate 2 (coordinate i z))

def components (p : M) : M × M := Classical.choose (ExponentialPairing.graph_inverse_existsUnique p).exists

theorem components_spec (p : M) :
    p=ExponentialPairing.code (components p).1 (components p).2 :=
  (ExponentialPairing.graph_eval _ _ _).mp
    (Classical.choose_spec (ExponentialPairing.graph_inverse_existsUnique p).exists)

theorem components_code (i k : M) : components (ExponentialPairing.code i k)=(i,k) := by
  have h := ExponentialPairing.code_injective (components_spec (ExponentialPairing.code i k)).symm
  exact Prod.ext h.1 h.2

theorem components_iff (p i k : M) :
    p=ExponentialPairing.code i k ↔ i=(components p).1 ∧ k=(components p).2 := by
  constructor
  · intro h
    exact ExponentialPairing.code_injective (h.symm.trans (components_spec p))
  · rintro ⟨rfl,rfl⟩
    exact components_spec p

private theorem inverseValue_numeral (r : M) : Rules.inverseValue (numeralValue r)=r :=
  ((Rules.inverseValue_iff r _).mp ((inverse_numeral r r).mpr rfl)).symm

theorem readInput_twoFacts (b r s : M) : readInput (twoFacts b r s)=b := by
  rw [readInput,twoFacts,application_head,equation,equation_left,application_argument,inverseValue_numeral]

theorem readOutput_zero_twoFacts (b r s : M) : readOutput 0 (twoFacts b r s)=r := by
  rw [readOutput,twoFacts,application_head,equation,equation_right,inverseValue_numeral]

theorem readOutput_one_twoFacts (b r s : M) : readOutput 1 (twoFacts b r s)=s := by
  rw [readOutput,twoFacts,application_argument,equation,equation_right,inverseValue_numeral]

def specialize (z a : M) : M :=
  let p := readInput z
  let u := readOutput 0 z
  let v := readOutput 1 z
  if z=twoFacts p u v ∧ (components p).1=a then program (components p).2 (min u v) else 0

theorem specialize_twoFacts (b r s a : M) :
    specialize (twoFacts b r s) a=if (components b).1=a then program (components b).2 (min r s) else 0 := by
  simp only [specialize,readInput_twoFacts,readOutput_zero_twoFacts,readOutput_one_twoFacts,true_and]

theorem specialize_malformed {z : M} (hz : ¬systemOK z) (a : M) : specialize z a=0 := by
  have h : z≠twoFacts (readInput z) (readOutput 0 z) (readOutput 1 z) :=
    fun he => hz (he ▸ twoFacts_system _ _ _)
  exact ite_eq_right (fun he => h he.1)

theorem specialization_twoFacts (b r s a x y : M) :
    computationGraph.val.Evalb ![specialize (twoFacts b r s) a,x,y] ↔
    computationGraph.val.Evalb ![twoFacts b r s,ExponentialPairing.code a x,y] := by
  obtain ⟨i,k,rfl⟩ := ExponentialPairing.code_surjective b
  rw [specialize_twoFacts,components_code,graph_iff_two_facts]
  by_cases h : i=a
  · subst i
    rw [ite_eq_left rfl,graph_iff_single_fact]
    constructor
    · rintro ⟨rfl,hv⟩
      exact ⟨rfl,hv⟩
    · exact fun hh => ⟨(ExponentialPairing.code_injective hh.1).2,hh.2⟩
  · rw [ite_eq_right h]
    exact iff_of_false (graph_empty_zero x y) (fun hh => h (ExponentialPairing.code_injective hh.1).1.symm)

theorem specialization_malformed {z : M} (hz : ¬systemOK z) (a x y : M) :
    computationGraph.val.Evalb ![specialize z a,x,y] ↔
    computationGraph.val.Evalb ![z,ExponentialPairing.code a x,y] := by
  rw [specialize_malformed hz]
  exact iff_of_false (graph_empty_zero x y) (graph_empty_of_malformed hz _ y)

private theorem components_nat (p : ℕ) : components p=(ExponentialPairing.first p,ExponentialPairing.second p) := by
  have h := ExponentialPairing.code_injective
    ((components_spec p).symm.trans (ExponentialPairing.code_first_second p).symm)
  exact Prod.ext h.1 h.2

private theorem coordinate_pr : Primrec₂ (coordinate (M := ℕ)) :=
  component_primrec.of_eq (fun i z => (coordinate_nat i z).symm)

private theorem inverse_pr : Primrec (Rules.inverseValue (M := ℕ)) :=
  inverseNumeral_primrec.of_eq (fun r => (Rules.inverseValue_nat r).symm)

theorem readInput_primrec : Primrec (readInput (M := ℕ)) :=
  inverse_pr.comp (coordinate_pr.comp (Primrec.const 1) (coordinate_pr.comp (Primrec.const 1)
    (coordinate_pr.comp (Primrec.const 0) Primrec.id)))

theorem readOutput_primrec (i : ℕ) : Primrec (readOutput i) :=
  inverse_pr.comp (coordinate_pr.comp (Primrec.const 2) (coordinate_pr.comp (Primrec.const i) Primrec.id))

private theorem application_pr : Primrec₂ (unaryApplicationNumber (M := ℕ)) := by
  apply (Primrec.nat_mul.comp (power_primrec.comp (Primrec.const 2) Primrec.fst)
    (power_primrec.comp (Primrec.const 3) Primrec.snd)).to₂.of_eq
  intro f v
  simp only [unaryApplicationNumber,power_nat]

theorem equation_primrec_model : Primrec₂ (equation (M := ℕ)) := by
  have hn : Primrec (numeralValue (M := ℕ)) :=
    (indexedSymbol_primrec zeroSymbol successorSymbol).of_eq (fun n => (numeralValue_nat n).symm)
  have he : Primrec₂ (equationNumber (M := ℕ)) :=
    KleeneEquational.equation_primrec.of_eq (fun l r => (equationNumber_nat l r).symm)
  exact (he.comp (application_pr.comp (Primrec.const 29) (hn.comp Primrec.fst))
    (hn.comp Primrec.snd)).to₂

theorem program_primrec : Primrec₂ (program (M := ℕ)) := by
  have hp : Primrec₂ (power (M := ℕ)) := power_primrec.of_eq (fun b n => (power_nat b n).symm)
  exact (hp.comp (Primrec.const 2) equation_primrec_model).to₂

private theorem twoFacts_comp {α : Type} [Primcodable α] {b r s : α → ℕ}
    (hb : Primrec b) (hr : Primrec r) (hs : Primrec s) : Primrec (fun t => twoFacts (b t) (r t) (s t)) :=
  application_pr.comp (equation_primrec_model.comp hb hr) (equation_primrec_model.comp hb hs)

private theorem smaller_left {u v : M} (h : u≤v) : min u v=u := min_eq_left h
private theorem smaller_right {u v : M} (h : v≤u) : min u v=v := min_eq_right h

theorem specialize_primrec : Primrec₂ (specialize (M := ℕ)) := by
  let p : ℕ × ℕ → ℕ := fun t => readInput t.1
  let u : ℕ × ℕ → ℕ := fun t => readOutput 0 t.1
  let v : ℕ × ℕ → ℕ := fun t => readOutput 1 t.1
  have hp : Primrec p := readInput_primrec.comp Primrec.fst
  have hu : Primrec u := (readOutput_primrec 0).comp Primrec.fst
  have hv : Primrec v := (readOutput_primrec 1).comp Primrec.fst
  have hc := (Primrec.eq.comp Primrec.fst (twoFacts_comp hp hu hv)).and
    (Primrec.eq.comp (ExponentialPairing.first_primrec.comp hp) Primrec.snd)
  have hj := program_primrec.comp (ExponentialPairing.second_primrec.comp hp) (Primrec.nat_min.comp hu hv)
  apply (Primrec.ite hc hj (Primrec.const 0)).to₂.of_eq
  intro z a
  simp only [specialize,components_nat,p,u,v]
  split
  · apply congrArg (program _)
    rcases Nat.le_total (readOutput 0 z) (readOutput 1 z) with h | h
    · exact (Nat.min_eq_left h).trans (smaller_left (M := ℕ)
        (FFL.FirstOrder.Arithmetic.le_def.mpr (Nat.eq_or_lt_of_le h))).symm
    · exact (Nat.min_eq_right h).trans (smaller_right (M := ℕ)
        (FFL.FirstOrder.Arithmetic.le_def.mpr (Nat.eq_or_lt_of_le h))).symm
  · rfl

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
