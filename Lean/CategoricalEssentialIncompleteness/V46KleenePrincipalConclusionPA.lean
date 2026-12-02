/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionClosurePA

/-! # Kleene's principal function and numerical conclusion

Df3 generates the function letters from 29 using the subscript symbol 27.
Df13 checks whether the conclusion applies the principal function to the
specified numeral and has a numeral on its right. We construct these tests
in PA from the raw equation coordinates. The final-equation selector uses
a primitive-recursion code for the original, variable-length system.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.Rules
open PrimitiveRecursiveTags
open KleeneEquational.Arithmetic

def symbolBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “y b t. y=b”
  succ := .mkSigma “y old i b t. ∃ v k, !powerGraph.val v t 2 ∧ !powerGraph.val k old 3 ∧ y=v*k”

abbrev symbolGraph := symbolBlueprint.resultDef

def lastEquation (z : ℕ) : ℕ := component (tupleLength z - 1) z
theorem lastEquation_primrec : Primrec lastEquation :=
  component_primrec.comp (Primrec.nat_sub.comp tupleLength_primrec (Primrec.const 1)) Primrec.id
def lastCode := codeFor (Primrec.nat_iff.mp lastEquation_primrec)

def principalGraph : 𝚺₁.Semisentence 2 := let L := lastCode.graph
  .mkSigma “p z. ∃ v l, !L.val v z ∧ !exponentGraph.val l 3 v ∧ !exponentGraph.val p 2 l”

def conclusionData : 𝚺₁.Semisentence 6 :=
  .mkSigma “c p r d z w. ∃ v, !principalGraph.val p z ∧ !exponentGraph.val c 2 w ∧
    !exponentGraph.val r 5 c ∧ !inverseGraph.val v r ∧ !numeralGraph.val d v”

def conclusionShape : 𝚺₁.Semisentence 4 :=
  .mkSigma “k p x r. ∃ n a b l g h m,
    !numeralGraph.val n x ∧ !powerGraph.val a p 2 ∧ !powerGraph.val b n 3 ∧ l=a*b ∧
    !powerGraph.val g 15 2 ∧ !powerGraph.val h l 3 ∧ !powerGraph.val m r 5 ∧ k=g*h*m”

def conclusionDefinition : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “z x w. ∃ c p r d k, !conclusionData.val c p r d z w ∧
    !conclusionShape.val k p x r ∧ c=k ∧ d=r ∧
    ∃ j < p+1, !symbolGraph.val p j 29 27”)
  (.mkPi “z x w. ∀ c p r d k, !conclusionData.val c p r d z w →
    !conclusionShape.val k p x r → c=k ∧ d=r ∧
    ∃ j < p+1, ∀ f, !symbolGraph.val f j 29 27 → p=f”)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺 1) inferInstance

def symbolConstruction : PR.Construction M symbolBlueprint where
  zero v := v 0
  succ v _ old := power 2 (v 1)*power 3 old
  zero_defined := .mk fun v => by simp [symbolBlueprint]
  succ_defined := .mk fun v => by simp [symbolBlueprint,Fin.isValue]

def symbolValue (b t n : M) : M := symbolConstruction.result ![b,t] n

@[simp] theorem symbolGraph_eval (y n b t : M) : symbolGraph.val.Evalb ![y,n,b,t] ↔ y=symbolValue b t n := by
  exact symbolConstruction.result_defined_iff ![y,n,b,t]

@[simp] theorem symbolValue_zero (b t : M) : symbolValue b t 0 = b := by simp [symbolValue,symbolConstruction]
@[simp] theorem symbolValue_succ (b t n : M) :
    symbolValue b t (n+1) = power 2 t*power 3 (symbolValue b t n) := by simp [symbolValue,symbolConstruction]

def principalValue (z : M) : M := root (left (interpret lastCode z))

@[simp] theorem principalGraph_eval (p z : M) : principalGraph.val.Evalb ![p,z] ↔ p=principalValue z := by
  simp [principalGraph,principalValue]

def inverseValue (r : M) : M := Classical.choose (inverse_existsUnique r).exists

theorem inverseValue_iff (n r : M) : inverseGraph.val.Evalb ![n,r] ↔ n=inverseValue r := by
  have hv : inverseGraph.val.Evalb ![inverseValue r,r] := Classical.choose_spec (inverse_existsUnique r).exists
  exact ⟨fun h => (inverse_existsUnique r).unique h hv,fun h => h ▸ hv⟩

def expectedEquation (p x r : M) : M := equationNumber (power 2 p*power 3 (numeralValue x)) r

theorem conclusionData_eval (c p r d z w : M) : conclusionData.val.Evalb ![c,p,r,d,z,w] ↔
    p=principalValue z ∧ c=root w ∧ r=right c ∧ d=numeralValue (inverseValue r) := by
  simp [conclusionData,numeral_eq_natCast_app,inverseValue_iff]

theorem conclusionShape_eval (k p x r : M) : conclusionShape.val.Evalb ![k,p,x,r] ↔
    k=expectedEquation p x r := by
  simp [conclusionShape,expectedEquation,equationNumber,numeral_eq_natCast_app]

def concludes (z x w : M) : Prop :=
  root w=expectedEquation (principalValue z) x (right (root w)) ∧
    numeralValue (inverseValue (right (root w)))=right (root w) ∧
    ∃ j ≤ principalValue z, principalValue z=symbolValue 29 27 j

theorem conclusion_sigma (z x w : M) : conclusionDefinition.sigma.val.Evalb ![z,x,w] ↔ concludes z x w := by
  simp [conclusionDefinition,Matrix.comp_vecCons'',conclusionData_eval,conclusionShape_eval,
    numeral_eq_natCast_app,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,concludes]

theorem conclusion_pi (z x w : M) : conclusionDefinition.pi.val.Evalb ![z,x,w] ↔ concludes z x w := by
  simp [conclusionDefinition,Matrix.comp_vecCons'',conclusionData_eval,conclusionShape_eval,
    numeral_eq_natCast_app,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,concludes]

  constructor
  · intro h
    exact h _ _ _ _ _ rfl rfl rfl rfl rfl
  · intro h
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl
    exact h

theorem concludes_output {z x w : M} (h : concludes z x w) (y : M) :
    rawOutputGraph.val.Evalb ![w,y] ↔ right (root w)=numeralValue y := by
  obtain ⟨_,hn,_⟩ := h
  have he : rawOutputGraph.val.Evalb ![w,y] ↔ y=inverseValue (right (root w)) := by
    simp [rawOutputGraph,numeral_eq_natCast_app,inverseValue_iff]
  rw [he]
  constructor
  · rintro rfl
    exact hn.symm
  · intro hy
    exact (numeral_strictMono (M := M)).injective (hy.symm.trans hn.symm)

end Models

theorem symbolValue_nat (b t n : ℕ) : symbolValue b t n=indexedSymbol b t n := by
  induction n with
  | zero => exact symbolValue_zero b t
  | succ n ih =>
    rw [show indexedSymbol b t (n+1) = fixedPair t (indexedSymbol b t n) by rfl, fixedPair_value,
      symbolValue_succ,power_nat,power_nat,ih]

theorem principalValue_nat (z : ℕ) : principalValue z = principal z := by
  simp [principalValue,root_nat,left_nat,interpret_nat,lastCode,codeFor_spec,lastEquation,principal]

theorem expectedEquation_nat (p x r : ℕ) :
    expectedEquation p x r = equation (applyFunction p [numeral x]) r := by
  simp [expectedEquation,equationNumber,power_nat,numeralValue_nat,equation,
    fixedTriple,applyFunction,tuple,KleeneSystemCodes.primeTupleFrom,mul_assoc,eqSymbol]

theorem inverseValue_nat (r : ℕ) : inverseValue r=inverseNumeral r := by
  symm
  apply (inverseValue_iff _ _).mp
  exact (inverse_nat _ _).mpr rfl

theorem concludes_nat (z x w : ℕ) : concludes z x w ↔ outputConclusion z x w := by
  have hn (r : ℕ) : numeral (inverseNumeral r)=r ↔ isNumeral r := by
    constructor
    · intro h
      refine ⟨_,?_,h⟩
      exact (indexedSymbol_lower zeroSymbol successorSymbol (inverseNumeral r)).trans_eq h
    · rintro ⟨n,_,rfl⟩
      simp
  have hle (j p : ℕ) : @LE.le ℕ instLE_foundation j p ↔ Nat.le j p := by
    rw [FFL.FirstOrder.Arithmetic.le_def]
    exact ⟨fun h => h.elim Nat.le_of_eq Nat.le_of_lt,Nat.eq_or_lt_of_le⟩
  simp only [concludes,hle,root_nat,right_nat,principalValue_nat,expectedEquation_nat,numeralValue_nat,
    inverseValue_nat,symbolValue_nat,hn,outputConclusion,symbolTest]
  constructor
  · rintro ⟨he,hn,⟨j,hj,hf⟩⟩
    exact ⟨⟨j,hj,hf.symm⟩,he,hn⟩
  · rintro ⟨⟨j,hj,hf⟩,he,hn⟩
    exact ⟨he,hn,j,hj,hf.symm⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational.Rules
