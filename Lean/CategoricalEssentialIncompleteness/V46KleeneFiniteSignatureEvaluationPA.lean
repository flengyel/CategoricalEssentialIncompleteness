/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneArithmeticValueTablesPA
public import CategoricalEssentialIncompleteness.V46KleenePrincipalComputationPA

/-! # Evaluation for a finite Kleene equational signature

An ordinary finite list prescribes the interpretation of each listed function
letter and arity. A meaning is a total operation on the model-coded vector
of arguments, given by an arithmetic formula with parameters. Unknown
head–arity pairs have value zero. Kleene's zero, variables and successor
have their numerical meanings. The evaluator covers internal terms and
internal Df12 deductions in any model of PA.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
namespace FiniteSignature
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance signatureISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

/-- A function letter of fixed ordinary arity and its total arithmetic
interpretation. In the vector supplied to the meaning, position zero
holds the first argument. -/
structure Meaning (M : Type) [ORingStructure M] where
  symbol : ℕ
  arity : ℕ
  apply : M → M
  graph : ArithmeticSemiformula M 2
  defined : ∀ o a : M, graph.Eval ![o,a] id ↔ o=apply a

def slots : ℕ → (M → M) → M
  | 0, _ => 0
  | n+1, v => concat (slots n v) (v (↑(n+1 : ℕ)))

theorem slots_length (n : ℕ) (v : M → M) : len (slots n v)=(n:M) := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots,len_concat,ih,Nat.cast_succ]

theorem slots_nth (n : ℕ) (v : M → M) (j : M) (hj : j<(n:M)) :
    nth (slots n v) j=v (j+1) := by
  induction n with
  | zero => simp at hj
  | succ n ih =>
    rw [Nat.cast_succ] at hj
    rcases (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hj).lt_or_eq with h | rfl
    · rw [slots,concat_nth_lt _ _ (h.trans_eq (slots_length n v).symm)]
      exact ih h
    · rw [slots,concat_nth_len' _ _ (slots_length n v),Nat.cast_succ]

def argument (j u b : M) : M :=
  if j≠0 ∧ j<length u then nth b (coordinate j u) else 0

def argumentFormula : ArithmeticSemiformula M 4 :=
  let L : 𝚺₁.Semiformula M 2 := lengthGraph.rew Rew.emb
  let A : 𝚺₁.Semiformula M 3 := componentGraph.rew Rew.emb
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  “o j u b. ∃ l, !L.val l u ∧ ((j≠0 ∧ j<l ∧ ∃ a, !A.val a j u ∧ !N.val o b a) ∨
    (¬(j≠0 ∧ j<l) ∧ o=0))”

theorem argumentFormula_eval (o j u b : M) :
    argumentFormula.Eval ![o,j,u,b] id ↔ o=argument j u b := by
  by_cases hz : j=0
  · simp [argumentFormula,argument,hz]
  · by_cases hl : j<length u
    · simp [argumentFormula,argument,hz,hl]
    · simp [argumentFormula,argument,hz,hl,le_of_not_gt hl]

def slotsFormula : ℕ → ArithmeticSemiformula M 3
  | 0 => “v u b. v=0”
  | n+1 =>
    let P : ArithmeticSemiformula M 3 := slotsFormula n
    let A := argumentFormula (M := M)
    let C : 𝚺₁.Semiformula M 3 := concatDef.rew Rew.emb
    let j := n+1
    “v u b. ∃ p a, !P p u b ∧ !A a !!j u b ∧ !C.val v p a”

theorem slotsFormula_eval (n : ℕ) (v u b : M) :
    (slotsFormula n).Eval ![v,u,b] id ↔ v=slots n (fun j => argument j u b) := by
  induction n generalizing v with
  | zero => simp [slotsFormula,slots]
  | succ n ih =>
    simp [slotsFormula,slots,ih,argumentFormula_eval,numeral_eq_natCast_app]

def dispatch : List (Meaning M) → M → M → (M → M) → M
  | [], _, _, _ => 0
  | f::fs, h, l, args =>
    if h=(f.symbol:M) ∧ l=(↑(f.arity+1 : ℕ):M)
    then f.apply (slots f.arity args) else dispatch fs h l args

def dispatchFormula : List (Meaning M) → ArithmeticSemiformula M 5
  | [] => “o h l u b. o=0”
  | f::fs =>
    let H := f.symbol
    let N := f.arity+1
    let A := slotsFormula (M := M) f.arity
    let F := f.graph
    let R := dispatchFormula fs
    “o h l u b. ((h=!!H ∧ l=!!N) ∧ ∃ a, !A a u b ∧ !F o a) ∨
      (¬(h=!!H ∧ l=!!N) ∧ !R o h l u b)”

theorem dispatchFormula_eval (fs : List (Meaning M)) (o h l u b : M) :
    (dispatchFormula fs).Eval ![o,h,l,u,b] id ↔ o=dispatch fs h l (fun j => argument j u b) := by
  induction fs generalizing h l with
  | nil => simp [dispatchFormula,dispatch]
  | cons f fs ih =>
    by_cases hh : h=(f.symbol:M) <;> by_cases hl : l=(f.arity:M)+1 <;>
      simp [dispatchFormula,dispatch,numeral_eq_natCast_app,slotsFormula_eval,f.defined,
        Matrix.comp_vecCons'',ih,hh,hl]

def operation (fs : List (Meaning M)) (h l : M) (args : M → M) : M :=
  if h=21 ∧ l=2 then args 1+1 else dispatch fs h l args

def operationFormula (fs : List (Meaning M)) : ArithmeticSemiformula M 5 :=
  let A := argumentFormula (M := M)
  let F := dispatchFormula fs
  “o h l u b. ((h=21 ∧ l=2) ∧ ∃ a, !A a 1 u b ∧ o=a+1) ∨
    (¬(h=21 ∧ l=2) ∧ !F o h l u b)”

theorem operationFormula_eval (fs : List (Meaning M)) (o h l u b : M) :
    (operationFormula fs).Eval ![o,h,l,u,b] id ↔ o=operation fs h l (fun j => argument j u b) := by
  by_cases hh : h=21 <;> by_cases hl : l=2 <;>
    simp [operationFormula,operation,numeral_eq_natCast_app,argumentFormula_eval,Matrix.comp_vecCons'',
      dispatchFormula_eval,hh,hl]

private theorem lookup_eval (o s v : M) :
    lookupBlueprint.resultDef.val.Evalb ![o,s,v] ↔ o=assigned s v := by
  simpa [assigned,Matrix.constant_eq_singleton] using
    (lookupConstruction (M := M)).eval_resultDef ![o,s,v]

def cell (fs : List (Meaning M)) (s u b : M) : M :=
  if u=23 then 0 else if letter 25 u then assigned s u
  else operation fs (coordinate 0 u) (length u) (fun j => argument j u b)

def cellFormula (fs : List (Meaning M)) : ArithmeticSemiformula M 4 :=
  let V : 𝚺₁.Semiformula M 1 := (letterDef 25).sigma.rew Rew.emb
  let A : 𝚺₁.Semiformula M 3 := componentGraph.rew Rew.emb
  let L : 𝚺₁.Semiformula M 2 := lengthGraph.rew Rew.emb
  let B : 𝚺₁.Semiformula M 3 := lookupBlueprint.resultDef.rew Rew.emb
  let O := operationFormula fs
  “o s u b. (u=23 ∧ o=0) ∨ (u≠23 ∧
    ((!V.val u ∧ !B.val o s u) ∨ (¬!V.val u ∧ ∃ h l, !A.val h 0 u ∧ !L.val l u ∧ !O o h l u b)))”

theorem cellFormula_eval (fs : List (Meaning M)) (o s u b : M) :
    (cellFormula fs).Eval ![o,s,u,b] id ↔ o=cell fs s u b := by
  by_cases h0 : u=23
  · simp [cellFormula,cell,h0,numeral_eq_natCast_app]
  · by_cases hv : letter 25 u <;>
      simp [cellFormula,cell,h0,hv,numeral_eq_natCast_app,lookup_eval,Matrix.comp_vecCons'',operationFormula_eval]

def step (fs : List (Meaning M)) : ValueTables.Step M where
  run := cell fs
  graph := cellFormula fs
  defined := cellFormula_eval fs

private theorem zero_head : coordinate 0 (23 : M)=0 := by
  apply (exponent_existsUnique (2:M) 23 (by norm_num)).unique
  · simpa only [prime_zero] using coordinate_spec (0:M) (23:M)
  · apply (exponentGraph_eval _ _ _).mpr
    refine .inr ⟨by norm_num,23,by rw [power_zero,one_mul],?_⟩
    exact fun h => (by decide : ¬(2:ℕ)∣23) ((dvd_natCast 23 2 (by decide)).mp h)

def interpretation (fs : List (Meaning M)) : TermInterpretation M where
  value := ValueTables.value (step fs)
  graph := ValueTables.valueFormula (step fs)
  defined := ValueTables.valueFormula_eval (step fs)
  operation := operation fs
  zero s := by simp [ValueTables.value,step,cell]
  variable_value s x hv := by
    have hx : x≠23 := by
      intro he
      rcases IdentitySystem.letter_base_or_gt_subscript hv with h | h <;>
        rw [he] at h <;> norm_num at h
    simp [ValueTables.value,step,cell,hx,hv]
  compound s u hl hc hh := by
    have hu : 0<u := (prefix_pos u _).trans_eq hc
    have hd := coordinate_ne_zero_of_tuple hc hl
    have h0 : u≠23 := by intro he; exact hd ((congrArg (coordinate 0) he).trans zero_head)
    have hv : ¬letter 25 u := fun h => (variable_head h).elim hd hh
    change cell fs s u (ValueTables.table (step fs) s u)=_
    rw [cell,ite_eq_right h0,ite_eq_right hv]
    apply congrArg (operation fs (coordinate 0 u) (length u))
    funext j
    by_cases hj : j≠0 ∧ j<length u
    · simp only [argument,operandValues,ite_eq_left hj]
      exact ValueTables.entry_value (step fs) s (coordinate j u) u (coordinate_lt hu j)
    · simp only [argument,operandValues,ite_eq_right hj]

theorem numeral_value (fs : List (Meaning M)) (s n : M) :
    (interpretation fs).value s (numeralValue n)=n := by
  let I := interpretation fs
  let N : 𝚺₁.Semiformula M 2 := numeralGraph.rew Rew.emb
  let V := I.graph
  let A : ArithmeticSemiformula M 1 := “n. ∃ t, !N.val t n ∧ !V n &s t”
  have hA (k : M) : A.Eval ![k] id ↔ I.value s (numeralValue k)=k := by simp [A,N,V,I.defined,eq_comm]
  apply formula_induction A hA _ _ n
  · rw [numeral_zero]; exact I.zero s
  · intro k ih
    let t := numeralValue k
    let u := unaryApplicationNumber (21:M) t
    have hl : length u=2 := application_length (by norm_num) (numeralValue_pos k)
    have hc : primeProduct u (length u)=u := by
      rw [hl,primeProduct_two,application_head,application_argument]
    have hhead : coordinate 0 u=21 := application_head _ _
    have hop := I.compound s u (by rw [hl]; norm_num) hc (by rw [hhead]; norm_num)
    rw [IdentitySystem.numeral_succ_two]
    change I.value s u=k+1
    rw [hop]
    change operation fs (coordinate 0 u) (length u) (operandValues I.value s u)=k+1
    rw [hhead,hl]
    have hz : (1:M)≠0 ∧ (1:M)<length u := by rw [hl]; norm_num
    have harg : coordinate 1 u=numeralValue k := application_argument _ _
    rw [operation,ite_eq_left (And.intro rfl rfl),operandValues,ite_eq_left hz,harg,ih]

/-- If an interpretation given by a finite list of function meanings satisfies the system
equations, it satisfies the conclusion of every Df12 deduction from that system. -/
theorem finite_deduction_sound (fs : List (Meaning M)) (z : M)
    (haxiom : ∀ c : M, memberAt z c → satisfies (interpretation fs) c)
    (w : M) (hw : derives z w) : satisfies (interpretation fs) (coordinate 0 w) :=
  deduction_sound (interpretation fs) z haxiom w hw

/-- On a compound with a function letter as head, the finite interpretation
dispatches to the first matching letter and arity. -/
theorem application_value (fs : List (Meaning M)) (s u : M)
    (hl : 0<length u) (hc : primeProduct u (length u)=u)
    (hf : letter 29 (coordinate 0 u)) :
    (interpretation fs).value s u =
      dispatch fs (coordinate 0 u) (length u) (operandValues (interpretation fs).value s u) := by
  have hh : (27:M)<coordinate 0 u := by
    rcases IdentitySystem.letter_base_or_gt_subscript hf with he | he
    · rw [he]; norm_num
    · exact he
  have head_ne_successor : coordinate 0 u ≠ 21 := fun h => (by rw [h] at hh; norm_num at hh)
  have hi := (interpretation fs).compound s u hl hc hh.ne'
  exact hi.trans (by simp [interpretation,operation,head_ne_successor])

/-- In an interpretation of the finite signature satisfying the system equations, an accepted
deduction on input `x` with output `y` gives the principal function value `y` at the numeral for `x`. -/
theorem accepted_value (fs : List (Meaning M)) (z x w y s : M)
    (haxiom : ∀ c : M, memberAt z c → satisfies (interpretation fs) c)
    (hw : accepted z x w) (hy : rawOutputGraph.val.Evalb ![w,y]) :
    (interpretation fs).value s (unaryApplicationNumber (principalFunction z) (numeralValue x)) = y := by
  have h := finite_deduction_sound fs z haxiom w hw.1 s
  have hl : coordinate 1 (coordinate 0 w) =
      unaryApplicationNumber (principalFunction z) (numeralValue x) :=
    (congrArg (coordinate 1) hw.2.2.1).trans (equation_left _ _)
  rw [hl,(principalConclusion_output hw.2 y).mp hy,numeral_value] at h
  exact h

theorem computation_value (fs : List (Meaning M)) (z x y s : M)
    (haxiom : ∀ c : M, memberAt z c → satisfies (interpretation fs) c)
    (hg : computationGraph.val.Evalb ![z,x,y]) :
    (interpretation fs).value s (unaryApplicationNumber (principalFunction z) (numeralValue x)) = y := by
  obtain ⟨w,hw,hy⟩ := (computationGraph_eval z x y).mp hg
  exact accepted_value fs z x w y s haxiom hw.1 hy

end FiniteSignature
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
