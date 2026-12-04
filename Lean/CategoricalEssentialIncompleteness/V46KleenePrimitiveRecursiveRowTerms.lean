/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveSignature
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveSystems

/-! # The terms and members of an ordinary finite equation system

Values of ordinary coded terms are computed under an arbitrary internal
assignment. Each internal member of a fixed ordinary program is the numeral
of one of its listed rows. The latter assertion uses downward absoluteness
only after bounding the member by the fixed program number.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
open KleeneEquational.Arithmetic PrimeCoordinates PrimeCoordinates.FunctionTerms PrimeCoordinates.DeductionSoundness
open FiniteSignature

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem raw_variables_are_terms (k n : ℕ) : ∀ a∈variableLetters k n, isTerm a := by
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact isTerm_variableLetter _

theorem raw_application_is_term (o : ℕ) (p args : List ℕ) (h : ∀a∈args, isTerm a) :
    isTerm (application o p args) :=
  isTerm_application _ args (fun a ha => ⟨term_pos ((term_nat a).mpr (h a ha)),h a ha⟩)

theorem raw_term_cast {t : ℕ} (h : isTerm t) : term (t:M) := by
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have hn := (term_sigma t).mpr ((term_nat t).mpr h)
  have hm := sigmaOne_upward_absolute M termGraph.sigma ![t] hn
  have he : (Nat.cast ∘ ![t] : Fin 1 → M)=![(t:M)] := by funext i; fin_cases i; rfl
  exact (term_sigma _).mp (he ▸ hm)

def rawValue (S : List (Meaning M)) (s : M) (a : ℕ) : M := (interpretation S).value s (a:M)

theorem raw_eq_satisfied (S : List (Meaning M)) (l r : ℕ) :
    satisfies (interpretation S) (equation l r:M) ↔ ∀s,rawValue S s l=rawValue S s r := by
  rw [← EquationSchemas.equation_cast]
  simp only [satisfies,equation_left,equation_right,rawValue]

theorem raw_application_value {n : ℕ} {f : List.Vector ℕ n → ℕ} {d : Definition f}
    {o : ℕ} {p : List ℕ} {S : List (Meaning M)} (h : Selects S d o p)
    (s : M) (args : List ℕ) (ht : ∀a∈args, isTerm a) (hl : args.length=n) :
    rawValue S s (application o p args)=value d (args.map (rawValue S s)) := by
  have hcast (a : ℕ) (ha : a∈args) : term (a:M) := raw_term_cast (ht a ha)
  have ha : ∀ t∈args.map (fun a : ℕ => (a:M)), term t := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact hcast a ha
  have hv := call_value h s _ ha (by simpa using hl)
  unfold rawValue application
  rw [← app_cast (functionAt o p) args (EquationSchemas.functionAt_letter o p) hcast]
  simpa only [List.map_map,Function.comp_def] using hv

theorem raw_zero_value (S : List (Meaning M)) (s : M) : rawValue S s zeroSymbol=0 := by
  simpa only [rawValue,zeroSymbol,Nat.cast_ofNat] using (interpretation S).zero s

theorem raw_successor_variable_value (S : List (Meaning M)) (s : M) :
    rawValue S s (fixedPair successorSymbol (variableLetter 0))=rawValue S s (variableLetter 0)+1 := by
  let I := interpretation S
  let t := var (M := M) 0
  let u := unaryApplicationNumber (21:M) t
  have hhcast : u=(fixedPair successorSymbol (variableLetter 0):M) :=
    (EquationSchemas.successorTerm (EquationSchemas.variableTerm 0 : EquationSchemas.TermSchema M)).atVars
  have ht : term t := var_term 0
  have hl : length u=2 := application_length (by norm_num) (term_pos ht)
  have hc : primeProduct u (length u)=u := by rw [hl,primeProduct_two,application_head,application_argument]
  have hh : coordinate 0 u=21 := application_head _ _
  have hop := I.compound s u (by rw [hl]; norm_num) hc (by rw [hh]; norm_num)
  change I.value s (fixedPair successorSymbol (variableLetter 0):M)=I.value s t+1
  rw [← hhcast,hop]
  change operation S (coordinate 0 u) (length u) (operandValues I.value s u)=_
  rw [hh,hl,operation,ite_eq_left (by norm_num)]
  have hz : (1:M)≠0 ∧ (1:M)<length u := by rw [hl]; norm_num
  rw [operandValues,ite_eq_left hz,application_argument]

theorem program_members {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (o : ℕ) (p : List ℕ) {e : M} (hm : memberAt (program d o p:M) e) :
    ∃ a∈equations d o p, e=(a:M) := by
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let : M↓[ℒₒᵣ] ⊧* 𝗥₀ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let z := program d o p
  obtain ⟨i,_,he⟩ := hm.2
  have hpos : (0:M)<(z:M) := by exact_mod_cast program_pos d o p
  have hbound : e<ORingStructure.numeral z := by
    rw [numeral_eq_natCast_app,he]
    exact coordinate_lt hpos i
  obtain ⟨a,ea⟩ := lt_numeral_iff.mp hbound
  rw [numeral_eq_natCast_app] at ea
  have hpa := (member_pi (z:M) (a.val:M)).mpr (by simpa only [← ea] using hm)
  have hvec : (Nat.cast ∘ ![z,a.val] : Fin 2 → M)=![(z:M),(a.val:M)] := by funext j; fin_cases j <;> rfl
  have hnat := piOne_downward_absolute M memberTest.pi ![z,a.val] (by simpa only [hvec] using hpa)
  obtain ⟨_,hmem⟩ := (memberAt_nat z a.val).mp ((member_pi z a.val).mp hnat)
  refine ⟨a.val,?_,ea⟩
  change a.val∈entries (tuple (equations d o p)) at hmem
  rwa [entries_literal _ (fun b hb => equation_pos_of_isEquation (equations_wellFormed d o p b hb))] at hmem

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
