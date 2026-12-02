/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneCompoundSubstitutionPA
public import CategoricalEssentialIncompleteness.V46KleenePrincipalComputationPA
public import CategoricalEssentialIncompleteness.V46KleeneSingletonSystemPA

/-! # Appending an equation to a Kleene system

The concatenation used in the proof of Theorem XXIII (§65, p. 342)
raises the first unused prime to the code of the new equation. Its
coordinate and membership equations hold throughout each PA model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def appendFormula (L Q : 𝚺₁.Semisentence 2) (P : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “v z c. ∃ n p h, !L.val n z ∧ !Q.val p n ∧ !P.val h c p ∧ v=z*h”

def appendGraph : 𝚺₁.Semisentence 3 := appendFormula lengthGraph primeGraph powerGraph

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance appendEquationISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def appendField (z c : M) : M := z * power (primeAt (length z)) c

private theorem appendFormula_eval (L Q : 𝚺₁.Semisentence 2) (P : 𝚺₁.Semisentence 3)
    (hl : ∀ n z : M, L.val.Evalb ![n,z] ↔ n=length z)
    (hq : ∀ p n : M, Q.val.Evalb ![p,n] ↔ p=primeAt n)
    (hp : ∀ h c p : M, P.val.Evalb ![h,c,p] ↔ h=power p c) (v z c : M) :
    (appendFormula L Q P).val.Evalb ![v,z,c] ↔ v=appendField z c := by
  simp [appendFormula,hl,hq,hp,appendField]

@[simp] theorem appendGraph_eval (v z c : M) : appendGraph.val.Evalb ![v,z,c] ↔ v=appendField z c :=
  appendFormula_eval lengthGraph primeGraph powerGraph lengthGraph_eval primeGraph_eval powerGraph_eval v z c

theorem appendField_pos {z : M} (hz : 0<z) (c : M) : 0<appendField z c :=
  mul_pos hz (power_pos _ _ (_root_.zero_lt_one.trans (primeAt_isPrime _).1))

theorem coordinate_appendField {z : M} (hz : primeProduct z (length z)=z) (c i : M) :
    coordinate i (appendField z c)=if i=length z then c else coordinate i z := by
  have hp := (prefix_pos z (length z)).trans_eq hz
  rw [appendField, coordinate_mul i hp (power_pos _ _ (_root_.zero_lt_one.trans (primeAt_isPrime _).1)),
    coordinate_prime_power]
  by_cases hi : i=length z
  · subst i
    have ht := (congrArg (coordinate (length z)) hz.symm).trans (coordinate_primeProduct (length z) z (length z))
    rw [ite_eq_right (_root_.lt_irrefl _)] at ht
    simp only [ht,zero_add]
  · simp only [ite_eq_right hi,add_zero]

theorem length_appendField {z c : M} (hz : primeProduct z (length z)=z) (hc : 0<c) :
    length (appendField z c)=length z+1 := by
  apply length_of_support (appendField_pos ((prefix_pos _ _).trans_eq hz) c)
  intro i
  rw [coordinate_appendField hz,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
  rcases lt_trichotomy i (length z) with hi | rfl | hi
  · rw [ite_eq_right hi.ne]
    exact iff_of_true (coordinate_ne_zero_of_tuple hz hi) hi.le
  · rw [ite_eq_left rfl]
    exact iff_of_true hc.ne' (le_refl _)
  · have ht := (congrArg (coordinate i) hz.symm).trans (coordinate_primeProduct i z (length z))
    rw [ite_eq_right (not_lt_of_ge hi.le)] at ht
    rw [ite_eq_right hi.ne',ht]
    exact iff_of_false (fun h => h rfl) (not_le_of_gt hi)

theorem primeProduct_appendField {z c : M} (hz : primeProduct z (length z)=z) (hc : 0<c) :
    primeProduct (appendField z c) (length (appendField z c))=appendField z c := by
  apply primeProduct_of_zero_tail (appendField_pos ((prefix_pos _ _).trans_eq hz) c)
  intro i hi
  rw [length_appendField hz hc] at hi
  have h := FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mp hi
  rw [coordinate_appendField hz,ite_eq_right h.ne']
  exact ((congrArg (coordinate i) hz.symm).trans (coordinate_primeProduct i z (length z))).trans
    (ite_eq_right (not_lt_of_ge h.le))

theorem systemOK_appendField {z c : M} (hz : systemOK z) (hc : equationOK c) :
    systemOK (appendField z c) := by
  have hlen := length_appendField hz.1 (equationOK_pos hc)
  refine ⟨primeProduct_appendField hz.1 (equationOK_pos hc), ?_, ?_⟩
  · rw [hlen]
    exact hz.2.1.trans (lt_add_one _)
  · intro i hi
    rw [hlen, FFL.FirstOrder.Arithmetic.lt_succ_iff_le] at hi
    rw [coordinate_appendField hz.1]
    rcases hi.lt_or_eq with h | h
    · rw [ite_eq_right h.ne]
      exact hz.2.2 i h
    · rwa [ite_eq_left h]

theorem finalEquation_appendField {z c : M} (hz : primeProduct z (length z)=z) (hc : 0<c) :
    finalEquation (appendField z c)=c := by
  rw [finalEquation,length_appendField hz hc,FFL.FirstOrder.Arithmetic.add_sub_self,
    coordinate_appendField hz,ite_eq_left rfl]

theorem memberAt_appendField {z c : M} (hz : systemOK z) (hc : equationOK c) (d : M) :
    memberAt (appendField z c) d ↔ memberAt z d ∨ d=c := by
  have hl := length_appendField hz.1 (equationOK_pos hc)
  constructor
  · rintro ⟨_,i,hi,hd⟩
    rw [hl,FFL.FirstOrder.Arithmetic.lt_succ_iff_le] at hi
    rw [coordinate_appendField hz.1] at hd
    rcases hi.lt_or_eq with h | h
    · exact .inl ⟨hz,i,h,hd.trans (ite_eq_right h.ne)⟩
    · exact .inr (hd.trans (ite_eq_left h))
  · intro h
    refine ⟨systemOK_appendField hz hc, ?_⟩
    rw [hl]
    rcases h with ⟨_,i,hi,hd⟩ | hd
    · exact ⟨i,hi.trans (lt_add_one _),hd.trans ((coordinate_appendField hz.1 c i).trans (ite_eq_right hi.ne)).symm⟩
    · exact ⟨length z,lt_add_one _,hd.trans ((coordinate_appendField hz.1 c _).trans (ite_eq_left rfl)).symm⟩

theorem appendField_primrec : Primrec₂ (appendField (M := ℕ)) := by
  apply (Primrec.nat_mul.comp Primrec.fst
    (power_primrec.comp (nthPrime_primrec.comp (tupleLength_primrec.comp Primrec.fst)) Primrec.snd)).to₂.of_eq
  intro z c
  simp only [appendField, length_nat, primeAt_nat, power_nat]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
