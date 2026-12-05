/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimeEnumerationPA
public import FailureOfComposition.NativeNumeralComparisonGraph

/-! # The variable prime coordinates of a system in PA

Section 45, functions 19 and 20, recovers the exponent of the indicated
prime and counts the occupied prime positions. The last equation of a
system has index one less than that count, with truncated subtraction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic
open scoped Classical

def componentGraph : 𝚺₁.Semisentence 3 :=
  .mkSigma “a i z. ∃ p, !primeGraph.val p i ∧ !exponentGraph.val a p z”

def countBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y z. y=0”
  succ := .mkSigma “y h i z. ∃ a, !componentGraph.val a i z ∧ ((a=0 ∧ y=h) ∨ (a≠0 ∧ y=h+1))”

abbrev countGraph := countBlueprint.resultDef

def diagonalCountGraph (C : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 2 :=
  .mkSigma “l z. !C.val l z z”

def lengthGraph : 𝚺₁.Semisentence 2 := diagonalCountGraph countGraph

def lastCoordinate (L : 𝚺₁.Semisentence 2) (C : 𝚺₁.Semisentence 3) :
    𝚺₁.Semisentence 2 :=
  .mkSigma “c z. ∃ l i, !L.val l z ∧ !subDef.val i l 1 ∧ !C.val c i z”

def lastGraph : 𝚺₁.Semisentence 2 := lastCoordinate lengthGraph componentGraph

def prefixBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y z. y=1”
  succ := .mkSigma “y h i z. ∃ a p d, !componentGraph.val a i z ∧ !primeGraph.val p i ∧
    !powerGraph.val d a p ∧ y=h*d”

abbrev prefixGraph := prefixBlueprint.resultDef

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance

def coordinate (i z : M) : M :=
  Classical.choose (exponent_existsUnique (primeAt i) z (primeAt_isPrime i).1).exists

@[simp] theorem componentGraph_eval (a i z : M) : componentGraph.val.Evalb ![a,i,z] ↔ a=coordinate i z := by
  have h := exponent_existsUnique (primeAt i) z (primeAt_isPrime i).1
  have hv : exponentGraph.val.Evalb ![coordinate i z,primeAt i,z] := Classical.choose_spec h.exists
  simp [componentGraph]
  exact ⟨fun he => h.unique he hv,fun ha => ha ▸ hv⟩

theorem coordinate_spec (i z : M) : exponentGraph.val.Evalb ![coordinate i z,primeAt i,z] :=
  Classical.choose_spec (exponent_existsUnique (primeAt i) z (primeAt_isPrime i).1).exists

theorem coordinate_lt {z : M} (hz : 0<z) (i : M) : coordinate i z < z := by
  obtain ⟨m,hm,_⟩ := ((exponentGraph_eval _ _ _).mp (coordinate_spec i z)).resolve_left (fun h => hz.ne' h.1) |>.2
  have hp : 0 < m := pos_iff_ne_zero.mpr (fun h => hz.ne' (hm.trans (by rw [h, mul_zero])))
  have hpos := power_pos (primeAt i) (coordinate i z)
    (_root_.zero_lt_one.trans (primeAt_isPrime i).1)
  exact (lt_power (primeAt i) (coordinate i z) (primeAt_isPrime i).1).trans_le
    ((le_mul_of_one_le_right hpos.le (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hp)).trans_eq hm.symm)

def countConstruction : PR.Construction M countBlueprint where
  zero _ := 0
  succ v i h := if coordinate i (v 0)=0 then h else h+1
  zero_defined := .mk fun v => by simp [countBlueprint]
  succ_defined := .mk fun v => by
    by_cases h : coordinate (v 2) (v 3)=0 <;> simp [countBlueprint,Fin.isValue,h]

def count (z k : M) : M := countConstruction.result ![z] k

@[simp] theorem countGraph_eval (a k z : M) : countGraph.val.Evalb ![a,k,z] ↔ a=count z k := by
  simpa [count, Matrix.constant_eq_singleton] using (countConstruction (M := M)).result_defined_iff ![a,k,z]

@[simp] theorem count_zero (z : M) : count z 0=0 := by simp [count,countConstruction]
@[simp] theorem count_succ (z k : M) :
    count z (k+1) = if coordinate k z=0 then count z k else count z k+1 := by simp [count,countConstruction]

def length (z : M) : M := count z z
def finalEquation (z : M) : M := coordinate (length z-1) z

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem diagonal_eval (C : 𝚺₁.Semisentence 3) (l z : M) :
    (diagonalCountGraph C).val.Evalb ![l,z] ↔ C.val.Evalb ![l,z,z] := by simp [diagonalCountGraph]

@[simp] theorem lengthGraph_eval (l z : M) :
    lengthGraph.val.Evalb ![l,z] ↔ l = length z :=
  (diagonal_eval countGraph l z).trans (countGraph_eval l z z)

private theorem lastCoordinate_eval (L : 𝚺₁.Semisentence 2) (C : 𝚺₁.Semisentence 3) (c z : M) :
    (lastCoordinate L C).val.Evalb ![c,z] ↔
      ∃ l i : M, L.val.Evalb ![l,z] ∧ i = l - 1 ∧ C.val.Evalb ![c,i,z] := by
  simp [lastCoordinate]

@[simp] theorem lastGraph_eval (c z : M) :
    lastGraph.val.Evalb ![c,z] ↔ c = finalEquation z := by
  refine (lastCoordinate_eval lengthGraph componentGraph c z).trans ?_
  simp only [lengthGraph_eval, componentGraph_eval, finalEquation]
  constructor
  · rintro ⟨l, i, rfl, rfl, hc⟩
    exact hc
  · intro hc
    exact ⟨length z, length z - 1, rfl, rfl, hc⟩

def prefixConstruction : PR.Construction M prefixBlueprint where
  zero _ := 1
  succ v i h := h*power (primeAt i) (coordinate i (v 0))
  zero_defined := .mk fun v => by simp [prefixBlueprint]
  succ_defined := .mk fun v => by simp [prefixBlueprint,Fin.isValue]

def primeProduct (z k : M) : M := prefixConstruction.result ![z] k

@[simp] theorem prefixGraph_eval (v k z : M) : prefixGraph.val.Evalb ![v,k,z] ↔ v=primeProduct z k := by
  simpa [primeProduct,Matrix.constant_eq_singleton] using (prefixConstruction (M := M)).result_defined_iff ![v,k,z]

@[simp] theorem prefix_zero (z : M) : primeProduct z 0=1 := by simp [primeProduct,prefixConstruction]
@[simp] theorem prefix_succ (z k : M) :
    primeProduct z (k+1)=primeProduct z k * power (primeAt k) (coordinate k z) := by simp [primeProduct,prefixConstruction]

end Models

theorem coordinate_nat (i z : ℕ) : coordinate i z = component i z := by
  have h := coordinate_spec i z
  rw [primeAt_nat] at h
  exact (exponent_nat z (Nat.nth Nat.Prime i) (coordinate i z)
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)).mp h

theorem count_nat (z k : ℕ) : count z k = Nat.count (fun i => component i z ≠ 0) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : component k z=0 <;> simp [coordinate_nat,Nat.count_succ,ih,h]

theorem length_nat (z : ℕ) : length z=tupleLength z := count_nat z z

theorem finalEquation_nat (z : ℕ) : finalEquation z=Rules.lastEquation z := by
  rw [finalEquation, coordinate_nat, length_nat, Rules.lastEquation]
  exact congrArg (fun i => component i z) (FailureOfComposition.NativeNumeralComparison.sub_nat _ 1)

private theorem primeTupleFrom_append (i : ℕ) (xs ys : List ℕ) :
    KleeneSystemCodes.primeTupleFrom i (xs++ys) = KleeneSystemCodes.primeTupleFrom i xs *
      KleeneSystemCodes.primeTupleFrom (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [KleeneSystemCodes.primeTupleFrom]
  | cons a xs ih =>
    have h : i + 1 + xs.length = i + (xs.length + 1) := by omega
    simp only [List.cons_append, KleeneSystemCodes.primeTupleFrom, ih, List.length_cons, mul_assoc, h]

theorem prefix_nat (z k : ℕ) : primeProduct z k=tuple ((List.range k).map (fun i => component i z)) := by
  induction k with
  | zero => simp [tuple,KleeneSystemCodes.primeTupleFrom]
  | succ k ih =>
    simp [List.range_succ,prefix_succ,ih,coordinate_nat,primeAt_nat,power_nat,tuple,
      primeTupleFrom_append,KleeneSystemCodes.primeTupleFrom]

def coordinateLaws : ArithmeticSentence :=
  “(∀ i z, ∃! a, !componentGraph.val a i z) ∧ (∀ z, ∃! l, !lengthGraph.val l z) ∧
    (∀ z, ∃! c, !lastGraph.val c z) ∧ ∀ z l i c, !lengthGraph.val l z → !subDef.val i l 1 →
       (!lastGraph.val c z ↔ !componentGraph.val c i z)”

theorem coordinates_PA : 𝗣𝗔 ⊢ coordinateLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,coordinateLaws,finalEquation]
  rintro z _ _ c rfl rfl
  rfl

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
