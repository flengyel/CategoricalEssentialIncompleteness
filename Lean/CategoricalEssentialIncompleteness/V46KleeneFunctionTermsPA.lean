/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneParameterEquationPA
public import CategoricalEssentialIncompleteness.V46KleeneInstantiatedDeductions

/-! # Finite-arity applications in Kleene's term grammar

Section 52 writes a function application as the tuple whose initial
entry is the function letter and whose remaining entries are the terms
in argument order. The arity below is ordinary finite. The letter and
its arguments range over a PA model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.FunctionTerms
open KleeneEquational.Arithmetic
open ParameterEquation

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance functionTermsISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def app (f : M) (args : List M) : M := args.foldl appendField (power 2 f)

@[simp] theorem app_nil (f : M) : app f []=power 2 f := rfl

@[simp] theorem app_snoc (f : M) (args : List M) (t : M) : app f (args++[t])=appendField (app f args) t := by
  simp [app]

theorem app_fields {f : M} (hf : letter 29 f) (args : List M) (ha : ∀ t∈args, term t) :
    applicationFields f (app f args) := by
  induction args using List.reverseRecOn with
  | nil => exact headFields hf
  | append_singleton args t ih =>
    rw [app_snoc]
    exact appendFields (ih (fun a h => ha a (List.mem_append_left _ h))) (ha t (by simp))

theorem app_term {f : M} (hf : letter 29 f) (args : List M) (ha : ∀ t∈args, term t) : term (app f args) :=
  term_of_fields hf (app_fields hf args ha)

theorem app_head {f : M} (hf : letter 29 f) (args : List M) (ha : ∀ t∈args, term t) :
    coordinate 0 (app f args)=f := (app_fields hf args ha).2.2.1

theorem app_length {f : M} (hf : letter 29 f) (args : List M) (ha : ∀ t∈args, term t) :
    length (app f args)=((args.length+1:ℕ):M) := by
  induction args using List.reverseRecOn with
  | nil => simpa using length_power (letter_pos (by decide : 0<29) hf)
  | append_singleton args t ih =>
    have hpre (a : M) (h : a∈args) := ha a (List.mem_append_left [t] h)
    have ht := ha t (by simp)
    rw [app_snoc,length_appendField (app_fields hf args hpre).1 (term_pos ht),ih hpre]
    simp

theorem app_argument {f : M} (hf : letter 29 f) (args : List M) (ha : ∀ t∈args, term t)
    (j : ℕ) (hj : j<args.length) : coordinate ((j+1:ℕ):M) (app f args)=args[j] := by
  induction args using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton args t ih =>
    have hpre (a : M) (h : a∈args) := ha a (List.mem_append_left [t] h)
    have hj' : j≤args.length := by simpa using hj
    rw [app_snoc,coordinate_appendField (app_fields hf args hpre).1,app_length hf args hpre]
    rcases Nat.lt_or_eq_of_le hj' with h | h
    · have hn : ((j+1:ℕ):M)≠((args.length+1:ℕ):M) := by exact_mod_cast (Nat.succ_lt_succ h).ne
      rw [ite_eq_right hn,List.getElem_append_left h]
      exact ih hpre h
    · subst j
      rw [ite_eq_left rfl]
      simp

theorem all_arguments {f : M} {Q : M → Prop} (hf : letter 29 f) (args : List M)
    (ha : ∀ t∈args, term t) (hq : ∀ t∈args, Q t) :
    ∀ i<length (app f args), i≠0 → Q (coordinate i (app f args)) := by
  induction args using List.reverseRecOn with
  | nil =>
    intro i hi hn
    rw [app_length hf [] ha] at hi
    exact (hn (FFL.FirstOrder.Arithmetic.lt_one_iff_eq_zero.mp (by simpa using hi))).elim
  | append_singleton args t ih =>
    have hpre (a : M) (h : a∈args) := ha a (List.mem_append_left [t] h)
    have ht := ha t (by simp)
    intro i hi hn
    rw [app_snoc,length_appendField (app_fields hf args hpre).1 (term_pos ht),
      FFL.FirstOrder.Arithmetic.lt_succ_iff_le] at hi
    rw [app_snoc,coordinate_appendField (app_fields hf args hpre).1]
    rcases hi.lt_or_eq with h | h
    · rw [ite_eq_right h.ne]
      exact ih hpre (fun a h' => hq a (List.mem_append_left _ h')) i h hn
    · rw [ite_eq_left h]
      exact hq t (by simp)

theorem app_numerical {f : M} (hf : letter 29 f) (args : List M) (ha : ∀ t∈args, numeralCode t) :
    numericalApp (app f args) := by
  have ht (t : M) (h : t∈args) : term t := by
    obtain ⟨n,_,he⟩ := ha t h
    exact he ▸ GroundSection.numeral_term n
  have h := app_fields hf args ht
  exact ⟨h.2.1,h.1.symm,by rw [h.2.2.1]; exact hf,all_arguments hf args ht ha⟩

theorem substitution_app (v t f : M) (args : List M)
    (hv : letter 25 v) (ht : term t) (hf : letter 29 f) (ha : ∀ a∈args, term a) :
    substitutionValue v t (app f args)=app f (args.map (substitutionValue v t)) := by
  let sub := substitutionValue v t
  have mapped (xs : List M) (hx : ∀ a∈xs, term a) : ∀ a∈xs.map sub, term a := by
    intro a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact InstantiatedDeductions.substituted_term v t ht b (hx b hb)
  have len (xs : List M) (hx : ∀ a∈xs, term a) : length (app f (xs.map sub))=length (app f xs) := by
    rw [app_length hf _ (mapped xs hx),app_length hf _ hx,List.length_map]
  have hd := app_fields hf args ha
  have hgt : (27:M)<f := by
    rcases IdentitySystem.letter_base_or_gt_subscript hf with h | h
    · rw [h]; norm_num
    · exact h
  have hc : compoundInput (app f args) :=
    ⟨.inl (app_term hf args ha),hd.2.1,hd.1,hd.2.2.1.trans_ne hgt.ne'⟩
  have harg (xs : List M) (hx : ∀ a∈xs, term a) :
      ∀ i<length (app f xs), i≠0 → coordinate i (app f (xs.map sub))=sub (coordinate i (app f xs)) := by
    induction xs using List.reverseRecOn with
    | nil =>
      intro i hi h0
      rw [app_length hf [] hx] at hi
      exact (h0 (FFL.FirstOrder.Arithmetic.lt_one_iff_eq_zero.mp (by simpa using hi))).elim
    | append_singleton xs a ih =>
      have hpre (b : M) (h : b∈xs) := hx b (List.mem_append_left [a] h)
      have ha' := hx a (by simp)
      intro i hi h0
      rw [app_snoc,length_appendField (app_fields hf xs hpre).1 (term_pos ha'),
        FFL.FirstOrder.Arithmetic.lt_succ_iff_le] at hi
      simp only [List.map_append,List.map_singleton,app_snoc]
      rw [coordinate_appendField (app_fields hf _ (mapped xs hpre)).1,
        coordinate_appendField (app_fields hf xs hpre).1,len xs hpre]
      rcases hi.lt_or_eq with h | h
      · simp only [ite_eq_right h.ne]
        exact ih hpre i h h0
      · simp only [ite_eq_left h]
  have hs : substitutes (app f (args.map sub)) (app f args) t v := by
    apply (substitutes_compound_iff _ _ _ _ ht hv hc).mpr
    exact ⟨len args ha,(app_head hf _ (mapped args ha)).trans hd.2.2.1.symm,harg args ha⟩
  exact hs.2.2.2.symm

theorem power_cast (b n : ℕ) : power (b:M) (n:M)=((b^n:ℕ):M) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,power_succ,ih,pow_succ,Nat.cast_mul]

private theorem primeTuple_snoc (i : ℕ) (args : List ℕ) (t : ℕ) :
    KleeneSystemCodes.primeTupleFrom i (args++[t])=KleeneSystemCodes.primeTupleFrom i args*
      (Nat.nth Nat.Prime (i+args.length))^t := by
  induction args generalizing i with
  | nil => simp [KleeneSystemCodes.primeTupleFrom]
  | cons a as ih =>
    simp only [List.cons_append,List.length_cons,KleeneSystemCodes.primeTupleFrom,ih,mul_assoc]
    rw [show i+(as.length+1)=i+1+as.length by omega]

theorem app_cast (f : ℕ) (args : List ℕ) (hf : letter 29 (f:M))
    (ha : ∀ a∈args, term (a:M)) :
    app (f:M) (args.map (fun a : ℕ => (a:M)))=((applyFunction f args:ℕ):M) := by
  induction args using List.reverseRecOn with
  | nil =>
    change power 2 (f:M)=((KleeneSystemCodes.primeTupleFrom 0 [f]):M)
    simpa [KleeneSystemCodes.primeTupleFrom] using (power_cast (M := M) 2 f)
  | append_singleton args t ih =>
    have hpre (a : ℕ) (h : a∈args) := ha a (List.mem_append_left [t] h)
    have hm : ∀ a∈args.map (fun n : ℕ => (n:M)), term a := by
      intro a h
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
      exact hpre n hn
    have hnum : applyFunction f (args++[t])=applyFunction f args*(Nat.nth Nat.Prime (args.length+1))^t := by
      simpa only [applyFunction,tuple,List.cons_append,List.length_cons,zero_add] using primeTuple_snoc 0 (f::args) t
    rw [List.map_append,List.map_singleton,app_snoc,appendField,app_length hf _ hm,
      List.length_map,primeAt_numeral,power_cast,ih hpre,hnum,Nat.cast_mul]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.FunctionTerms
