/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSymbolsRows

/-! # Bounded definitions of Kleene's indexed letters and numeral graph

Kleene appends a subscript or a successor by the same unary tuple
constructor with the corresponding tag. The bounded predicate checks
the root against the two tables of proper subexpressions. Induction in
PA verifies the claimed index at every marked row.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSymbols
open KleeneEquational.Arithmetic Rules

def nodeTest : 𝚺₀.Semisentence 3 := .mkSigma
  “z t v. ∃ a <⁺ z, ∃ d <⁺ z, !BoundedPrimePower.test.val a t 2 ∧
    !BoundedPrimePower.test.val d v 3 ∧ z=a*d”

def entryTest : 𝚺₀.Semisentence 4 := .mkSigma “i v C D. i<v ∧ v∈C ∧ (v+i)∈D”

def stepTest : 𝚺₀.Semisentence 6 := .mkSigma
  “b t x z C D. (x=0 ∧ z=b) ∨ ∃ p<z, ∃ j<x,
    x=j+1 ∧ !entryTest.val j p C D ∧ !nodeTest.val z t p”

def symbolTest : 𝚺₀.Semisentence 4 := .mkSigma
  “z x b t. ∃ l <⁺ z, !logDef.val l z ∧
    ∃ C < 2*((z+1)*(z+1)), ∃ D < 2*((z+1)*(z+1)),
      (∀ v <⁺ l, ∀ i<v, !entryTest.val i v C D → !stepTest.val b t i v C D) ∧
        !stepTest.val b t x z C D”

def letterTest (base : ℕ) : 𝚺₀.Semisentence 1 :=
  .mkSigma “z. ∃ i <⁺ z, !symbolTest.val z i !!base 27”

def numeralTest : 𝚺₀.Semisentence 2 := .mkSigma “z n. !symbolTest.val z n 21 23”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

@[simp] theorem node_eval (z t v : M) : nodeTest.val.Evalb ![z,t,v] ↔ z=unaryApplicationNumber t v := by
  let a := power (2:M) t
  let d := power (3:M) v
  have ha : 0<a := power_pos 2 t (by norm_num)
  have hd : 0<d := power_pos 3 v (by norm_num)
  have h2 (u : M) := BoundedPrimePower.test_eval (2:M) t u (by norm_num)
  have h3 (u : M) := BoundedPrimePower.test_eval (3:M) v u (by norm_num)
  have hf : nodeTest.val.Evalb ![z,t,v] ↔ a≤z ∧ d≤z ∧ z=a*d := by
    simp [nodeTest,h2,h3,a,d]
  rw [hf]
  refine ⟨fun h => h.2.2, ?_⟩
  rintro rfl
  exact ⟨le_mul_of_one_le_right ha.le (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hd),
    le_mul_of_one_le_left hd.le (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp ha),rfl⟩

def step (b t i v C D : M) : Prop :=
  (i=0 ∧ v=b) ∨ ∃ p<v, ∃ j<i, i=j+1 ∧ row C D j p ∧ v=unaryApplicationNumber t p

@[simp] theorem entry_eval (i v C D : M) : entryTest.val.Evalb ![i,v,C,D] ↔ row C D i v := by
  simp [entryTest,row]

@[simp] theorem step_eval (b t x z C D : M) : stepTest.val.Evalb ![b,t,x,z,C,D] ↔ step b t x z C D := by
  simp [stepTest,step]

private theorem step_of_value {b t C D l : M} (hb : 0<b)
    (hs : ∀ v≤l, ∀ i<v, row C D i v ↔ v=symbolValue b t i)
    {x z : M} (hz : z=symbolValue b t x) (hl : log z≤l) : step b t x z C D := by
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ x with rfl | ⟨j,rfl⟩
  · exact .inl ⟨rfl,hz.trans (symbolValue_zero _ _)⟩
  · let p := symbolValue b t j
    have he : z=unaryApplicationNumber t p := hz.trans (symbolValue_succ _ _ _)
    have hp : p≤log z := by rw [he]; exact operand_log _ _
    have hpos : 0<z := he ▸ unaryApplicationNumber_pos t p
    have hjp := index_lt hb t j
    exact .inr ⟨p,hp.trans_lt (log_lt_self_of_pos hpos),j,lt_add_one _,rfl,
      (hs p (hp.trans hl) j hjp).mpr rfl,he⟩

private theorem value_of_step {b t C D l i v : M} (hl : log v≤l)
    (ih : ∀ j<i, ∀ p≤l, row C D j p → p=symbolValue b t j)
    (hs : step b t i v C D) : v=symbolValue b t i := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨p,_,j,hji,he,hr,hn⟩
  · exact (symbolValue_zero _ _).symm
  · have hp : p≤log v := by rw [hn]; exact operand_log _ _
    have hv := ih j hji p (hp.trans hl) hr
    rw [he, symbolValue_succ, hn, unaryApplicationNumber, hv]

private theorem rows_sound {b t C D l : M}
    (hs : ∀ v≤l, ∀ i<v, row C D i v → step b t i v C D) (i : M) :
    ∀ v≤l, row C D i v → v=symbolValue b t i := by
  induction i using ISigma1.sigma1_order_induction
  · let S : 𝚺₁.Semiformula M 4 := symbolGraph.rew Rew.emb
    let R : 𝚺₀.Semiformula M 4 := entryTest.rew Rew.emb
    refine ⟨.mkSigma “i. ∀ v <⁺ &l, !R.val i v &C &D → !S.val v i &b &t”, ?_⟩
    intro a
    simp [S,R]
  case ind i ih =>
    intro v hv hr
    exact value_of_step ((log_le_self v).trans hv) ih (hs v hv i hr.1 hr)

theorem symbol_eval (z x b t : M) (hb : 0<b) :
    symbolTest.val.Evalb ![z,x,b,t] ↔ z=symbolValue b t x := by
  have h : symbolTest.val.Evalb ![z,x,b,t] ↔
      ∃ C < 2*((z+1)*(z+1)), ∃ D < 2*((z+1)*(z+1)),
        (∀ v≤log z, ∀ i<v, row C D i v → step b t i v C D) ∧ step b t x z C D := by
    simp [symbolTest,Matrix.comp_vecCons'']
  rw [h]
  constructor
  · rintro ⟨C,_,D,_,hs,hr⟩
    exact value_of_step le_rfl (fun j _ => rows_sound hs j) hr
  · intro hz
    obtain ⟨C,hc,D,hd,hs⟩ := snapshot hb t (log z)
    refine ⟨C,hc.trans_le (limit z),D,hd.trans_le (limit z),?_,step_of_value hb hs hz le_rfl⟩
    intro v hv i hi hr
    exact step_of_value hb hs ((hs v hv i hi).mp hr) ((log_le_self v).trans hv)

theorem letter_eval (base : ℕ) (hb : 0<base) (z : M) :
    (letterTest base).val.Evalb ![z] ↔ letter base z := by
  have hb' : 0<(base:M) := by exact_mod_cast hb
  have h (i : M) := symbol_eval z i (base:M) 27 hb'
  simp [letterTest, letter, numeral_eq_natCast_app, h]

private theorem numeral_symbol (n : M) : symbolValue (21:M) 23 n = numeralValue n := by
  induction n using ISigma1.sigma1_succ_induction
  · let S : 𝚺₁.Semiformula M 4 := symbolGraph.rew Rew.emb
    let N : 𝚺₁.Semiformula M 2 := numeralGraph.rew Rew.emb
    exact ⟨.mkSigma “n. ∃ v, !S.val v n 21 23 ∧ !N.val v n”,
      by intro v; simp [S,N,numeral_eq_natCast_app]⟩
  case zero => simp
  case succ n ih => simp only [symbolValue_succ,numeral_succ,ih]

theorem numeral_eval (z n : M) : numeralTest.val.Evalb ![z,n] ↔ z=numeralValue n := by
  have h := symbol_eval z n (21:M) 23 (by norm_num)
  simpa [numeralTest,numeral_eq_natCast_app,numeral_symbol] using h

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSymbols
