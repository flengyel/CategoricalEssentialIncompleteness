/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneGroundEquations
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveEquations
public import CategoricalEssentialIncompleteness.V46KleeneRightWitnessEquationsPA
public import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness

/-! # Instances of the clauses defining primitive-recursive functions

A fixed term in a clause has an ordinary numerical code. In a model of PA
it also has a value under assignments of terms to its variables. Substitution
in the prime tuple acts on each variable of the assignment. Df9 therefore
derives every simultaneous numeral instance of a clause in the system.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.EquationSchemas
open KleeneEquational.Arithmetic FunctionTerms GroundEquations PrimitiveRecursiveEquations

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance schemaISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

structure TermSchema (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  raw : ℕ
  val : (ℕ → M) → M
  isTerm : ∀ ρ : ℕ → M, (∀ i, term (ρ i)) → term (val ρ)
  atVars : val var=(raw:M)
  substitute : ∀ (ρ : ℕ → M), (∀ i, term (ρ i)) → ∀ a t : M, letter 25 a → term t →
    substitutionValue a t (val ρ)=val (fun i => substitutionValue a t (ρ i))

def variableTerm (i : ℕ) : TermSchema M where
  raw := variableLetter i
  val ρ := ρ i
  isTerm _ h := h i
  atVars := rfl
  substitute _ _ _ _ _ _ := rfl

def zeroTerm : TermSchema M where
  raw := zeroSymbol
  val _ := numeralValue 0
  isTerm _ _ := GroundSection.numeral_term _
  atVars := by simp [zeroSymbol]
  substitute _ _ a t ha ht := IdentitySystem.substitution_numeral a t 0 ha ht

private theorem successor_cast (v : ℕ) :
    RightWitness.successor (v:M)=((fixedPair successorSymbol v:ℕ):M) := by
  rw [fixedPair_value,Nat.cast_mul]
  exact congrArg₂ (fun a b : M => a*b) (power_cast 2 21) (power_cast 3 v)

def successorTerm (s : TermSchema M) : TermSchema M where
  raw := fixedPair successorSymbol s.raw
  val ρ := RightWitness.successor (s.val ρ)
  isTerm ρ h := RightWitness.successor_term (s.isTerm ρ h)
  atVars := by rw [s.atVars,successor_cast]
  substitute ρ h a t ha ht := by
    change substitutionValue a t (IdentitySystem.twoFields 21 (s.val ρ))=_
    rw [IdentitySystem.substitution_twoFields a t 21 _ ha ht (by norm_num) (by norm_num)
      (term_pos (s.isTerm ρ h)),s.substitute ρ h a t ha ht]
    rfl

theorem arguments_term (args : List (TermSchema M)) (ρ : ℕ → M) (h : ∀ i, term (ρ i)) :
    ∀ a∈args.map (fun s => s.val ρ), term a := by
  intro a ha
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  exact s.isTerm ρ h

theorem functionAt_letter (offset : ℕ) (p : List ℕ) : letter 29 (functionAt offset p:M) :=
  letter_cast 29 _

def call (offset : ℕ) (p : List ℕ) (args : List (TermSchema M)) : TermSchema M where
  raw := application offset p (args.map TermSchema.raw)
  val ρ := app (functionAt offset p:M) (args.map (fun s => s.val ρ))
  isTerm ρ h := app_term (functionAt_letter offset p) _ (arguments_term args ρ h)
  atVars := by
    have hmap : args.map (fun s => s.val var)=
        (args.map TermSchema.raw).map (fun n : ℕ => (n:M)) := by
      rw [List.map_map]
      exact List.map_congr_left fun s _ => s.atVars
    rw [hmap]
    apply app_cast (functionAt offset p) (args.map TermSchema.raw) (functionAt_letter offset p)
    intro a ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    rw [← s.atVars]
    exact s.isTerm var var_term
  substitute ρ h a t ha ht := by
    rw [substitution_app _ _ _ _ ha ht (functionAt_letter offset p) (arguments_term args ρ h),
      List.map_map]
    exact congrArg (app _) (List.map_congr_left (fun s _ => s.substitute ρ h a t ha ht))

def arguments (start n : ℕ) : List (TermSchema M) :=
  List.ofFn (fun i : Fin n => variableTerm (start+i.val))

theorem arguments_raw (start n : ℕ) :
    (arguments (M := M) start n).map TermSchema.raw=variableLetters start n := by
  simp only [arguments,List.map_ofFn,variableLetters,Function.comp_def,variableTerm]

theorem arguments_val (start n : ℕ) (ρ : ℕ → M) :
    (arguments start n).map (fun s => s.val ρ)=List.ofFn (fun i : Fin n => ρ (start+i.val)) := by
  simp only [arguments,List.map_ofFn,Function.comp_def,variableTerm]

theorem equation_cast (l r : ℕ) : equationNumber (l:M) (r:M)=(equation l r:M) := by
  rw [← equationNumber_nat]
  simp only [equationNumber,power_nat,Nat.cast_mul]
  exact congrArg₂ (fun a b : M => a*b)
    (congrArg₂ (fun a b : M => a*b) (power_cast 2 15) (power_cast 3 l)) (power_cast 5 r)

theorem derive_row {z : M} (s t : TermSchema M)
    (hm : memberAt z ((equation s.raw t.raw : ℕ):M)) (values : ℕ → M) (n : ℕ) :
    Derivable z (s.val (assignment values n)) (t.val (assignment values n)) := by
  let B (ρ : ℕ → M) := equationNumber (s.val ρ) (t.val ρ)
  apply proves_instances z B (values := values) (n := n)
  · simpa only [B,s.atVars,t.atVars,equation_cast] using hm
  · intro ρ h a u ha hu
    change substitutionValue a u (equationNumber (s.val ρ) (t.val ρ))=_
    rw [substitution_equation _ _ _ _ ha hu (s.isTerm ρ h) (t.isTerm ρ h),
      s.substitute ρ h a u ha hu,t.substitute ρ h a u ha hu]

/-- Membership of an ordinary fixed row lifts to PA by upward absoluteness of its Σ₁ test. -/
theorem member_cast {z c : ℕ} (h : systemMember z c) : memberAt (z:M) (c:M) := by
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have hn := (member_sigma z c).mpr ((memberAt_nat z c).mpr h)
  have hm := sigmaOne_upward_absolute M memberTest.sigma ![z,c] hn
  have he : (Nat.cast ∘ ![z,c] : Fin 2 → M)=![(z:M),(c:M)] := by
    funext i
    fin_cases i <;> rfl
  exact (member_sigma _ _).mp (he ▸ hm)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.EquationSchemas
