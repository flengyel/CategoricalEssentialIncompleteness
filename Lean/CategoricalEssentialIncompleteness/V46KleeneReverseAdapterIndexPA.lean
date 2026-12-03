/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneReverseAdapterPA
public import CategoricalEssentialIncompleteness.V46KleeneRightWitnessNumbersPA

/-! # Primitive recursion and PA representation for the unary index

The parameter occurs as a numeral on the right of the added equation.
The Σ₁ formula for the resulting program also applies when this
parameter belongs to a nonstandard PA model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
open KleeneEquational.Arithmetic FunctionTerms

def unaryLeft (f : ℕ) : ℕ := applyFunction (functionLetter f) [variableLetter 0]
def binaryRight (g i : ℕ) : ℕ := applyFunction (functionLetter g) [numeral i,variableLetter 0]

def adapterIndex (d g h c f i : ℕ) : ℕ :=
  rawAppend (systemIndex d g h c) (equation (unaryLeft f) (binaryRight g i))

theorem adapterIndex_primrec (d g h c f : ℕ) : Primrec (adapterIndex d g h c f) := by
  have hr : Primrec (binaryRight g) :=
    tuple_primrec.comp (Primrec.list_cons.comp (Primrec.const (functionLetter g))
      (Primrec.list_cons.comp (indexedSymbol_primrec zeroSymbol successorSymbol) (Primrec.const [variableLetter 0])))
  exact rawAppend_primrec.comp (Primrec.const (systemIndex d g h c))
    (KleeneEquational.equation_primrec.comp (Primrec.const (unaryLeft f)) hr)

def callFormula (P : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “u g n. ∃ a b, !P.val a g 2 ∧ !P.val b n 3 ∧ u=a*b”

def callGraph := callFormula powerGraph

def adapterFormula (b g l v : ℕ) (N : 𝚺₁.Semisentence 2) (U A E : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 2 :=
  .mkSigma “j i. ∃ n t q r, !N.val n i ∧ !U.val t !!g n ∧ !A.val q t !!v ∧ !E.val r !!l q ∧ !A.val j !!b r”

def adapterIndexGraph (d g h c f : ℕ) : 𝚺₁.Semisentence 2 :=
  adapterFormula (systemIndex d g h c) (functionLetter g) (unaryLeft f) (variableLetter 0) numeralGraph
    callGraph appendGraph equationGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance reverseIndexISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem numeral_cast (i : ℕ) : numeralValue (i:M)=(numeral i:M) := by
  induction i with
  | zero => simp [numeral,indexedSymbol]
  | succ i ih =>
    change numeralValue ((i+1:ℕ):M)=(fixedPair 23 (numeral i):M)
    rw [Nat.cast_succ,numeral_succ,ih,fixedPair_value,Nat.cast_mul]
    exact congrArg₂ (fun a b : M => a*b) (by simpa only [Nat.cast_ofNat] using power_cast (M := M) 2 23)
      (by simpa only [Nat.cast_ofNat] using power_cast (M := M) 3 (numeral i))

theorem left_cast (f : ℕ) : app (functionLetter f:M) [var 0]=(unaryLeft f:M) :=
  app_cast (functionLetter f) [variableLetter 0] (letter_cast 29 f)
    (by simpa only [List.forall_mem_singleton,var] using var_term (M := M) 0)

theorem right_cast (g i : ℕ) :
    app (functionLetter g:M) [numeralValue (i:M),var 0]=(binaryRight g i:M) := by
  have hn : term (numeral i:M) := by
    rw [← numeral_cast (M := M) i]
    exact GroundSection.numeral_term (i:M)
  have hv : term (variableLetter 0:M) := var_term (M := M) 0
  rw [numeral_cast]
  exact app_cast (functionLetter g) [numeral i,variableLetter 0] (letter_cast 29 g) (by simp [hn,hv])

theorem adapter_cast (d g h c f i : ℕ) :
    adapterSystem (d:M) (standard g h c) (functionLetter f:M) (i:M)=(adapterIndex d g h c f i:M) := by
  have hr : chiefCall (standard g h c : Letters M) (numeralValue (i:M)) (var 0)=(binaryRight g i:M) := right_cast g i
  rw [adapterSystem,adapterRow,system_cast,left_cast,hr,equation_cast,append_cast]
  rfl

private theorem callFormula_eval (P : 𝚺₁.Semisentence 3)
    (hp : ∀ v n b : M, P.val.Evalb ![v,n,b] ↔ v=power b n) (u g n : M) :
    (callFormula P).val.Evalb ![u,g,n] ↔ u=unaryApplicationNumber g n := by
  simp [callFormula,hp,unaryApplicationNumber,numeral_eq_natCast_app]

@[simp] theorem callGraph_eval (u g n : M) : callGraph.val.Evalb ![u,g,n] ↔ u=unaryApplicationNumber g n :=
  callFormula_eval powerGraph powerGraph_eval u g n

private theorem adapterFormula_eval (b g l v : ℕ) (N : 𝚺₁.Semisentence 2) (U A E : 𝚺₁.Semisentence 3)
    (hn : ∀ n i : M, N.val.Evalb ![n,i] ↔ n=numeralValue i)
    (hu : ∀ t g n : M, U.val.Evalb ![t,g,n] ↔ t=unaryApplicationNumber g n)
    (ha : ∀ q t v : M, A.val.Evalb ![q,t,v] ↔ q=appendField t v)
    (he : ∀ r l q : M, E.val.Evalb ![r,l,q] ↔ r=equationNumber l q) (j i : M) :
    (adapterFormula b g l v N U A E).val.Evalb ![j,i] ↔
      j=appendField (b:M) (equationNumber (l:M) (appendField (unaryApplicationNumber (g:M) (numeralValue i)) (v:M))) := by
  simp [adapterFormula,hn,hu,ha,he,numeral_eq_natCast_app]

theorem adapterIndexGraph_eval (d g h c f : ℕ) (j i : M) :
    (adapterIndexGraph d g h c f).val.Evalb ![j,i] ↔
    j=adapterSystem (d:M) (standard g h c) (functionLetter f:M) i := by
  have hr : chiefCall (standard g h c : Letters M) (numeralValue i) (var 0)=
      appendField (unaryApplicationNumber (functionLetter g:M) (numeralValue i)) (variableLetter 0:M) := by
    exact (app_snoc (functionLetter g:M) [numeralValue i] (var 0)).trans (congrArg (fun t => appendField t (var 0))
      (app_single _ _ (letter_cast 29 g)))
  rw [adapterIndexGraph,adapterFormula_eval _ _ _ _ _ _ _ _ numeralGraph_eval callGraph_eval appendGraph_eval
    equationGraph_eval,adapterSystem,adapterRow,system_cast,left_cast,hr]

end Models

theorem adapterIndexGraph_nat (d g h c f j i : ℕ) :
    (adapterIndexGraph d g h c f).val.Evalb ![j,i] ↔ j=adapterIndex d g h c f i := by
  rw [adapterIndexGraph_eval]
  have h := adapter_cast (M := ℕ) d g h c f i
  simp only [natCast_nat] at h ⊢
  rw [h]

def totalSentence (S : 𝚺₁.Semisentence 2) : ArithmeticSentence := “∀ i, ∃! j, !S.val j i”

theorem adapterIndex_total (d g h c f : ℕ) : 𝗣𝗔 ⊢ totalSentence (adapterIndexGraph d g h c f) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,totalSentence,adapterIndexGraph_eval]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
