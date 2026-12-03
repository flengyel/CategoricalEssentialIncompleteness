/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneRightWitnessEquationsPA

/-! # Standard indices of the two witness equations

The standard system number uses the variable and function letters of
§52, the equation constructor of Df5, and two prime-tuple appends.
Its numeral denotes the internal system in every PA model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
open KleeneEquational.Arithmetic FunctionTerms

def rawAppend (d r : ℕ) : ℕ := d*(Nat.nth Nat.Prime (tupleLength d))^r

def rawChief (g : ℕ) : ℕ := applyFunction (functionLetter g) [variableLetter 0,variableLetter 1]
def rawCheck (c : ℕ) : ℕ := applyFunction (functionLetter c)
  [variableLetter 0,variableLetter 1,variableLetter 2,variableLetter 3]
def rawGuard (h b : ℕ) : ℕ := applyFunction (functionLetter h) [variableLetter 0,variableLetter 1,b,variableLetter 2]

def principalIndex (g h c : ℕ) : ℕ := equation (rawChief g) (rawGuard h (rawCheck c))
def guardIndex (h : ℕ) : ℕ := equation (rawGuard h (fixedPair 23 (variableLetter 3))) (variableLetter 2)
def systemIndex (d g h c : ℕ) : ℕ := rawAppend (rawAppend d (guardIndex h)) (principalIndex g h c)

theorem rawAppend_primrec : Primrec₂ rawAppend :=
  (Primrec.nat_mul.comp Primrec.fst
    (power_primrec.comp (nthPrime_primrec.comp (tupleLength_primrec.comp Primrec.fst)) Primrec.snd)).to₂

theorem systemIndex_primrec (g h c : ℕ) : Primrec (fun d => systemIndex d g h c) :=
  rawAppend_primrec.comp (rawAppend_primrec.comp Primrec.id (Primrec.const (guardIndex h)))
    (Primrec.const (principalIndex g h c))

private def closedBinary (R : 𝚺₁.Semisentence 3) (c l r : ℕ) : 𝚺₁.Sentence := .mkSigma “!R.val !!c !!l !!r”

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance rightWitnessNumbersISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem closedBinary_eval (R : 𝚺₁.Semisentence 3) (c l r : ℕ) :
    M↓[ℒₒᵣ] ⊧ (closedBinary R c l r).val ↔ R.val.Evalb ![(c:M),(l:M),(r:M)] := by
  simp [models_iff,closedBinary,numeral_eq_natCast_app]

private theorem binary_cast (R : 𝚺₁.Semisentence 3) (c l r : ℕ) (h : R.val.Evalb ![c,l,r]) :
    R.val.Evalb ![(c:M),(l:M),(r:M)] := by
  have hs : ℕ↓[ℒₒᵣ] ⊧ (closedBinary R c l r).val := (closedBinary_eval _ _ _ _).mpr
    (by simpa only [natCast_nat] using h)
  have hp : 𝗣𝗔 ⊢ (closedBinary R c l r).val := sigma_one_completeness (closedBinary R c l r).sigma_prop hs
  exact (closedBinary_eval R c l r).mp (models_of_provable inferInstance hp)

theorem append_cast (d q : ℕ) : appendField (d:M) (q:M)=(rawAppend d q:M) := by
  have h : rawAppend d q=appendField d q := by simp only [rawAppend,appendField,length_nat,primeAt_nat,power_nat]
  exact ((appendGraph_eval _ _ _).mp (binary_cast appendGraph _ _ _ ((appendGraph_eval _ _ _).mpr h))).symm

theorem equation_cast (l r : ℕ) : equationNumber (l:M) (r:M)=(equation l r:M) :=
  ((equationGraph_eval _ _ _).mp (binary_cast equationGraph _ _ _
    ((equationGraph_eval _ _ _).mpr (equationNumber_nat l r).symm))).symm

private theorem raw_var_term (j : ℕ) : term (variableLetter j:M) := var_term j

theorem chief_cast (g h c : ℕ) : chiefCall (standard g h c : Letters M) (var 0) (var 1)=(rawChief g:M) :=
  app_cast (functionLetter g) [variableLetter 0,variableLetter 1] (letter_cast 29 g) (by simp [raw_var_term])

theorem check_cast (g h c : ℕ) :
    checkCall (standard g h c : Letters M) (var 0) (var 1) (var 2) (var 3)=(rawCheck c:M) :=
  app_cast (functionLetter c) [variableLetter 0,variableLetter 1,variableLetter 2,variableLetter 3]
    (letter_cast 29 c) (by simp [raw_var_term])

theorem guard_cast (g h c b : ℕ) (hb : term (b:M)) :
    guardCall (standard g h c : Letters M) (var 0) (var 1) (b:M) (var 2)=(rawGuard h b:M) :=
  app_cast (functionLetter h) [variableLetter 0,variableLetter 1,b,variableLetter 2]
    (letter_cast 29 h) (by simp [raw_var_term,hb])

private theorem successor_var_cast (j : ℕ) : successor (var j : M)=(fixedPair 23 (variableLetter j):M) := by
  rw [fixedPair_value,Nat.cast_mul]
  exact congrArg₂ (fun a b : M => a*b) (by simpa only [Nat.cast_ofNat] using power_cast (M := M) 2 23)
    (by simpa only [var,Nat.cast_ofNat] using power_cast (M := M) 3 (variableLetter j))

theorem principalSchema_cast (g h c : ℕ) : principalSchema (standard g h c : Letters M) var=(principalIndex g h c:M) := by
  have ht : term (rawCheck c:M) := by
    rw [←check_cast g h c]
    exact check_term _ (var_term 0) (var_term 1) (var_term 2) (var_term 3)
  rw [principalSchema,principalRow,chief_cast,check_cast,guard_cast g h c _ ht,equation_cast]
  rfl

theorem guardSchema_cast (g h c : ℕ) : guardSchema (standard g h c : Letters M) var=(guardIndex h:M) := by
  have ht : term (fixedPair 23 (variableLetter 3):M) := by
    rw [←successor_var_cast]
    exact successor_term (var_term _)
  rw [guardSchema,guardRow,successor_var_cast,guard_cast g h c _ ht]
  exact equation_cast _ _

theorem system_cast (d g h c : ℕ) : system (d:M) (standard g h c)=(systemIndex d g h c:M) := by
  rw [system,guardSchema_cast,principalSchema_cast,append_cast,append_cast]
  rfl

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
