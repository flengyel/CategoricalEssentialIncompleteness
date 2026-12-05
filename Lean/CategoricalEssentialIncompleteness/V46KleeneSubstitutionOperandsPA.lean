/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSystemMembershipPA
public import CategoricalEssentialIncompleteness.V46KleeneEquationSubstitution

/-! # Substitution in the operands of a compound expression

Df7 preserves the operator in the first prime coordinate. For each
remaining coordinate it reads the substituted operand from a finite table.
It encodes those values at the successive primes in their original order.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def operandStart (A P : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “y e t. ∃ h, !A.val h 0 e ∧ !P.val y h 2”

def operandNext (A P N : 𝚺₁.Semisentence 3) (Q : 𝚺₁.Semisentence 2) : 𝚺₁.Semisentence 5 :=
  .mkSigma “y v j e t. ∃ a d p b,
    !A.val a (j+1) e ∧ !N.val d t a ∧ !Q.val p (j+1) ∧ !P.val b d p ∧ y=v*b”

def operandBlueprint : PR.Blueprint 2 where
  zero := operandStart componentGraph powerGraph
  succ := operandNext componentGraph powerGraph nthDef primeGraph

abbrev operandGraph := operandBlueprint.resultDef

def compoundFormula (L : 𝚺₁.Semisentence 2) (R : 𝚺₁.Semisentence 4) : 𝚺₁.Semisentence 3 :=
  .mkSigma “y e t. ∃ l k, !L.val l e ∧ !subDef.val k l 1 ∧ !R.val y k e t”

def compoundGraph : 𝚺₁.Semisentence 3 := compoundFormula lengthGraph operandGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem operandStart_eval (A P : 𝚺₁.Semisentence 3)
    (ha : ∀ h i e : M, A.val.Evalb ![h,i,e] ↔ h=coordinate i e)
    (hp : ∀ b d p : M, P.val.Evalb ![b,d,p] ↔ b=power p d) (v : Fin 3 → M) :
    (operandStart A P).val.Evalb v ↔ v 0=power 2 (coordinate 0 (v 1)) := by
  simp [operandStart,ha,hp]

theorem operandNext_eval (A P N : 𝚺₁.Semisentence 3) (Q : 𝚺₁.Semisentence 2)
    (ha : ∀ a i e : M, A.val.Evalb ![a,i,e] ↔ a=coordinate i e)
    (hp : ∀ b d p : M, P.val.Evalb ![b,d,p] ↔ b=power p d)
    (hn : ∀ d t a : M, N.val.Evalb ![d,t,a] ↔ d=nth t a)
    (hq : ∀ p i : M, Q.val.Evalb ![p,i] ↔ p=primeAt i) (v : Fin 5 → M) :
    (operandNext A P N Q).val.Evalb v ↔
      v 0 = v 1 * power (primeAt (v 2+1)) (nth (v 4) (coordinate (v 2+1) (v 3))) := by
  simp [operandNext,ha,hp,hn,hq]

def operandConstruction : PR.Construction M operandBlueprint where
  zero v := power 2 (coordinate 0 (v 0))
  succ v j b := b * power (primeAt (j+1)) (nth (v 1) (coordinate (j+1) (v 0)))
  zero_defined := .mk fun v => operandStart_eval componentGraph powerGraph componentGraph_eval powerGraph_eval v
  succ_defined := .mk fun v => operandNext_eval componentGraph powerGraph nthDef primeGraph
    componentGraph_eval powerGraph_eval (fun _ _ _ => nth_defined.iff) primeGraph_eval v

def operandProduct (e t k : M) : M := operandConstruction.result ![e,t] k

@[simp] theorem operandGraph_eval (y k e t : M) :
    operandGraph.val.Evalb ![y,k,e,t] ↔ y=operandProduct e t k :=
  operandConstruction.result_defined_iff ![y,k,e,t]

@[simp] theorem operandProduct_zero (e t : M) : operandProduct e t 0 = power 2 (coordinate 0 e) := by
  simp [operandProduct,operandConstruction]

@[simp] theorem operandProduct_succ (e t k : M) : operandProduct e t (k+1) =
    operandProduct e t k * power (primeAt (k+1)) (nth t (coordinate (k+1) e)) := by
  simp [operandProduct,operandConstruction]

def compoundValue (e t : M) : M := operandProduct e t (length e-1)

private theorem compoundFormula_eval (L : 𝚺₁.Semisentence 2) (R : 𝚺₁.Semisentence 4)
    (hl : ∀ l e : M, L.val.Evalb ![l,e] ↔ l=length e)
    (hr : ∀ y k e t : M, R.val.Evalb ![y,k,e,t] ↔ y=operandProduct e t k) (y e t : M) :
    (compoundFormula L R).val.Evalb ![y,e,t] ↔ y=compoundValue e t := by
  simp [compoundFormula,hl,hr,compoundValue]

@[simp] theorem compoundGraph_eval (y e t : M) : compoundGraph.val.Evalb ![y,e,t] ↔ y=compoundValue e t :=
  compoundFormula_eval lengthGraph operandGraph lengthGraph_eval operandGraph_eval y e t

end Models

private theorem encode_snoc (i : ℕ) (xs : List ℕ) (x : ℕ) :
    KleeneSystemCodes.primeTupleFrom i (xs ++ [x]) = KleeneSystemCodes.primeTupleFrom i xs *
      (Nat.nth Nat.Prime (i+xs.length))^x := by
  induction xs generalizing i with
  | nil => simp [KleeneSystemCodes.primeTupleFrom]
  | cons a xs ih =>
    have h : i+1+xs.length = i+(xs.length+1) := by omega
    simp only [List.cons_append,KleeneSystemCodes.primeTupleFrom,ih,List.length_cons,h,mul_assoc]

theorem operandProduct_nat (e t k : ℕ) : operandProduct e t k =
    tuple (component 0 e :: (List.range k).map (fun j => nth t (component (j+1) e))) := by
  induction k with
  | zero => simp [tuple,KleeneSystemCodes.primeTupleFrom,coordinate_nat,power_nat]
  | succ k ih =>
    rw [operandProduct_succ,ih,primeAt_nat,coordinate_nat,power_nat,List.range_succ,List.map_append,List.map_singleton]
    unfold tuple
    simpa only [List.cons_append,List.length_cons,List.length_map,List.length_range,zero_add] using
      (encode_snoc 0 (component 0 e :: (List.range k).map (fun j => nth t (component (j+1) e)))
        (nth t (component (k+1) e))).symm

private theorem tail_fields (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).tail = (List.range (k-1)).map (fun j => f (j+1)) := by
  cases k with
  | zero => rfl
  | succ k => simp [List.range_succ_eq_map,Function.comp_def]

theorem compoundValue_nat (e t : ℕ) (table : List ℕ)
    (ht : ∀ a, nth t a = previousSubstitution table a) :
    compoundValue e t = substitutedCompound table e := by
  calc
    compoundValue e t = operandProduct e t (Nat.sub (tupleLength e) 1) := by
      rw [compoundValue,length_nat]
      first
        | rfl
        | exact congrArg (operandProduct e t) (FailureOfComposition.NativeNumeralComparison.sub_nat _ 1)
    _ = substitutedCompound table e := by
      rw [operandProduct_nat,substitutedCompound,entries,tail_fields,List.map_map]
      apply congrArg (fun xs => tuple (component 0 e :: xs))
      apply List.map_congr_left
      intro j _
      exact ht (component (j+1) e)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
