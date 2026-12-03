/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveGroundProof
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveRowSemantics

/-! # PA proves the ground equations computed by the finite program

The derivation relation uses the actual raw Df12 deduction and its root
equation. For a fixed definition the program derives a numerical value if
and only if its arithmetic value graph gives that value. The equivalence
is a single PA sentence quantifying over the argument vector and output.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46.PrimitiveRecursiveTags
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
open KleeneEquational.Arithmetic PrimeCoordinates PrimeCoordinates.FunctionTerms PrimeCoordinates.GroundEquations
open PrimeCoordinates.DeductionSoundness FiniteSignature
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance evaluationISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem program_deduces_iff {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (o : ℕ) (p : List ℕ) (xs : Fin n → M) (y : M) :
    Derivable (program d o p:M) (numericalApplication (functionAt o p) (List.ofFn xs)) (numeralValue y) ↔
      y=value d (List.ofFn xs) := by
  constructor
  · rintro ⟨w,hw,he⟩
    let S := helpers (M := M) d o p
    let I := interpretation S
    have hh := finite_deduction_sound S (program d o p:M) (fun _ => helper_rows_satisfied d o p) w hw (0:M)
    rw [he,equation_left,equation_right,numeral_value] at hh
    let args := (List.ofFn xs).map numeralValue
    have ht (t : M) (h : t∈args) : term t := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact GroundSection.numeral_term _
    have hval := call_value (helpers_selects d o p) (0:M) args ht (by simp [args])
    have hmap : args.map (I.value 0)=List.ofFn xs := by
      simp [args,Function.comp_def,I,S,numeral_value]
    change I.value 0 (app (functionAt o p:M) args)=y at hh
    exact hh.symm.trans (hval.trans (congrArg (value d) hmap))
  · rintro rfl
    exact program_deduces d o p xs

def inputList (n : ℕ) (a : M) : List M := List.ofFn (fun i : Fin n => nth a (i.val:M))

private theorem inputList_succ (n : ℕ) (a : M) :
    inputList (n+1) a=inputList n a++[nth a (n:M)] := List.ofFn_succ_last

def nullaryCall (symbol : ℕ) : 𝚺₁.Semisentence 2 :=
  .mkSigma “l a. !powerGraph.val l !!symbol 2”

def appendNumeral (G : 𝚺₁.Semisentence 2) (n : ℕ) : 𝚺₁.Semisentence 2 :=
  .mkSigma “l a. ∃ b x t, !G.val b a ∧ !nthDef.val x a !!n ∧
    !numeralGraph.val t x ∧ !appendGraph.val l b t”

def numericalCallGraph (symbol : ℕ) : ℕ → 𝚺₁.Semisentence 2
  | 0 => nullaryCall symbol
  | n+1 => appendNumeral (numericalCallGraph symbol n) n

private theorem nullaryCall_eval (symbol : ℕ) (l a : M) :
    (nullaryCall symbol).val.Evalb ![l,a] ↔ l=power 2 (symbol:M) := by
  simp [nullaryCall,numeral_eq_natCast_app]

private theorem appendNumeral_eval (G : 𝚺₁.Semisentence 2) (n : ℕ) (a b : M)
    (hg : ∀ u : M, G.val.Evalb ![u,a] ↔ u=b) (l : M) :
    (appendNumeral G n).val.Evalb ![l,a] ↔ l=appendField b (numeralValue (nth a (n:M))) := by
  simp [appendNumeral,hg,numeral_eq_natCast_app]

theorem numericalCallGraph_eval (symbol n : ℕ) (l a : M) :
    (numericalCallGraph symbol n).val.Evalb ![l,a] ↔
      l=numericalApplication (symbol:M) (inputList n a) := by
  induction n generalizing l with
  | zero =>
    rw [numericalCallGraph,nullaryCall_eval]
    simp [inputList,numericalApplication]
  | succ n ih =>
    rw [numericalCallGraph,appendNumeral_eval _ n a _ ih l,inputList_succ]
    simp [numericalApplication]

def packedInputGraph : ℕ → ℕ → 𝚺₁.Semisentence 2
  | 0, _ => .mkSigma “u a. u=0”
  | n+1, k =>
    let G := packedInputGraph n (k+1)
    .mkSigma “u a. ∃ x t, !nthDef.val x a !!k ∧ !G.val t a ∧ !pairDef.val u x t”

theorem packedInputGraph_eval (n k : ℕ) (u a : M) :
    (packedInputGraph n k).val.Evalb ![u,a] ↔ u=pack (argumentsFrom n k a) := by
  induction n generalizing k u with
  | zero => simp [packedInputGraph,argumentsFrom,pack]
  | succ n ih => simp [packedInputGraph,argumentsFrom,pack,ih,pair_defined.iff,numeral_eq_natCast_app]

def rawGroundGraph (sys symbol n : ℕ) : 𝚺₁.Semisentence 2 :=
  let G := numericalCallGraph symbol n
  .mkSigma “a y. ∃ l t e, !G.val l a ∧ !numeralGraph.val t y ∧ !equationGraph.val e l t ∧
    ∃ w, !deductionTest.sigma.val w !!sys ∧ !componentGraph.val e 0 w”

theorem rawGroundGraph_eval (sys symbol n : ℕ) (a y : M) :
    (rawGroundGraph sys symbol n).val.Evalb ![a,y] ↔
      Derivable (sys:M) (numericalApplication (symbol:M) (inputList n a)) (numeralValue y) := by
  simp [rawGroundGraph,numericalCallGraph_eval,provesNumber,numeral_eq_natCast_app,eq_comm]

def groundEvaluationSentence {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (o : ℕ) (p : List ℕ) : ArithmeticSentence :=
  let P := rawGroundGraph (program d o p) (functionAt o p) n
  let A := packedInputGraph n 0
  let V := (valueCode d).graph
  “∀ a y, !P.val a y ↔ ∃ u, !A.val u a ∧ !V.val y u”

theorem groundEvaluation_PA {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (o : ℕ) (p : List ℕ) : 𝗣𝗔 ⊢ groundEvaluationSentence d o p := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h (a y : M) := program_deduces_iff d o p (fun i => nth a (i.val:M)) y
  simpa [models_iff,groundEvaluationSentence,rawGroundGraph_eval,packedInputGraph_eval,
    argumentsFrom_eq_ofFn,inputList,value] using h

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
