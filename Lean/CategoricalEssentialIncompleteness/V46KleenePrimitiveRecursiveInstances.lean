/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationSchemas
public import CategoricalEssentialIncompleteness.V46KleeneCompositionDeductions

/-! # Ground instances of the defining equations of primitive recursion

Every clause is instantiated in the order of its variables. The successor
clause for recursion places the previous call directly after the index in
the step application.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.EquationSchemas
open KleeneEquational.Arithmetic FunctionTerms GroundEquations PrimitiveRecursiveEquations

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private def extension {n : ℕ} (xs : Fin n → M) (i : ℕ) : M :=
  if h:i<n then xs ⟨i,h⟩ else 0

private theorem assigned {n : ℕ} (xs : Fin n → M) (i : Fin n) :
    assignment (extension xs) n i.val=numeralValue (xs i) := by simp [assignment,extension,i.isLt]

private theorem initial_variables {n : ℕ} (xs : Fin n → M) :
    (arguments 0 n).map (fun s => s.val (assignment (extension xs) n))=
      (List.ofFn xs).map numeralValue := by
  rw [arguments_val,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => by simpa only [Nat.zero_add, Function.comp_apply] using assigned xs i)

private theorem tail_variables {n : ℕ} (j : M) (xs : Fin n → M) :
    (arguments 1 n).map (fun s => s.val (assignment (extension (Fin.cases j xs)) (n+1)))=
      (List.ofFn xs).map numeralValue := by
  rw [arguments_val,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simpa only [Nat.one_add,Fin.val_succ,Fin.cases_succ,Function.comp_apply] using
    assigned (Fin.cases j xs) i.succ

private theorem first_variable {n : ℕ} (j : M) (xs : Fin n → M) :
    assignment (extension (Fin.cases j xs)) (n+1) 0=numeralValue j := assigned _ (0 : Fin (n+1))

private theorem call_raw (o : ℕ) (p : List ℕ) (args : List (TermSchema M)) :
    (call o p args).raw=application o p (args.map TermSchema.raw) := rfl

private theorem call_val (o : ℕ) (p : List ℕ) (args : List (TermSchema M)) (ρ : ℕ → M) :
    (call o p args).val ρ=app (functionAt o p:M) (args.map (fun s => s.val ρ)) := rfl

theorem zero_instance {z : M} (o : ℕ) (p : List ℕ)
    (hm : memberAt z (equation (application o p []) zeroSymbol:M)) :
    Derivable z (numericalApplication (functionAt o p) []) (numeralValue 0) :=
  derive_row (call o p []) zeroTerm hm (fun _ => 0) 0

theorem successor_instance {z : M} (o : ℕ) (p : List ℕ)
    (hm : memberAt z (equation (application o p [variableLetter 0])
      (fixedPair successorSymbol (variableLetter 0)):M)) (v : M) :
    Derivable z (numericalApplication (functionAt o p) [v]) (numeralValue (v+1)) := by
  have h := derive_row (call o p [variableTerm 0]) (successorTerm (variableTerm 0)) hm (fun _ => v) 1
  simpa only [call_val,successorTerm,variableTerm,List.map_cons,List.map_nil,assignment,
    Nat.zero_lt_succ,ite_eq_left,RightWitness.successor,numericalApplication,IdentitySystem.numeral_succ_two] using h

theorem projection_instance {n : ℕ} {z : M} (o : ℕ) (p : List ℕ) (i : Fin n)
    (hm : memberAt z (equation (application o p (variableLetters 0 n)) (variableLetter i.val):M))
    (xs : Fin n → M) :
    Derivable z (numericalApplication (functionAt o p) (List.ofFn xs)) (numeralValue (xs i)) := by
  have h := derive_row (call o p (arguments 0 n)) (variableTerm i.val)
    (by simpa only [call_raw,arguments_raw,variableTerm] using hm) (extension xs) n
  simpa only [call_val,initial_variables,variableTerm,assigned,numericalApplication] using h

theorem composition_instance {m n : ℕ} {z : M} (o : ℕ) (p : List ℕ)
    (hm : memberAt z (compositionRow o p m n:M)) (xs : Fin m → M) :
    Derivable z (numericalApplication (functionAt o p) (List.ofFn xs))
      (app (functionAt o (0::p):M) (List.ofFn (fun i : Fin n =>
        numericalApplication (functionAt o ((i.val+1)::p)) (List.ofFn xs)))) := by
  let args := arguments (M := M) 0 m
  let children := List.ofFn (fun i : Fin n => call o ((i.val+1)::p) args)
  have h := derive_row (call o p args) (call o (0::p) children)
    (by simpa only [args,children,call_raw,arguments_raw,List.map_ofFn,Function.comp_def,compositionRow] using hm)
    (extension xs) m
  simpa only [args,children,call_val,initial_variables,List.map_ofFn,Function.comp_def,numericalApplication] using h

theorem recursion_zero_instance {n : ℕ} {z : M} (o : ℕ) (p : List ℕ)
    (hm : ∀ e∈recursionRows o p n, memberAt z (e:M)) (xs : Fin n → M) :
    Derivable z (numericalApplication (functionAt o p) (0::List.ofFn xs))
      (numericalApplication (functionAt o (0::p)) (List.ofFn xs)) := by
  let args := arguments (M := M) 1 n
  have h := derive_row (call o p (zeroTerm::args)) (call o (0::p) args)
    (hm _ (by simp only [args,call_raw,List.map_cons,zeroTerm,arguments_raw,recursionRows,List.mem_cons,
      true_or])) (extension (Fin.cases (0:M) xs)) (n+1)
  simpa only [args,call_val,List.map_cons,zeroTerm,tail_variables,numericalApplication] using h

theorem recursion_successor_instance {n : ℕ} {z : M} (o : ℕ) (p : List ℕ)
    (hm : ∀ e∈recursionRows o p n, memberAt z (e:M)) (j : M) (xs : Fin n → M) :
    Derivable z (numericalApplication (functionAt o p) ((j+1)::List.ofFn xs))
      (app (functionAt o (1::p):M) (numeralValue j::
        numericalApplication (functionAt o p) (j::List.ofFn xs)::(List.ofFn xs).map numeralValue)) := by
  let args := arguments (M := M) 1 n
  let k := variableTerm (M := M) 0
  let previous := call o p (k::args)
  have h := derive_row (call o p (successorTerm k::args)) (call o (1::p) (k::previous::args))
    (hm _ (by simp [args,k,previous,call_raw,successorTerm,variableTerm,arguments_raw,recursionRows]))
    (extension (Fin.cases j xs)) (n+1)
  simpa only [args,k,previous,call_val,List.map_cons,successorTerm,variableTerm,tail_variables,first_variable,
    numericalApplication,RightWitness.successor,IdentitySystem.numeral_succ_two] using h

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.EquationSchemas
