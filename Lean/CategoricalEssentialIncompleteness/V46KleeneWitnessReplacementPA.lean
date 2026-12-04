/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneFiniteInstancesPA
public import CategoricalEssentialIncompleteness.V46KleeneRightSideReplacement

/-! # Ground instances and enlargement of an equational system

A deduction keeps its number when every initial equation is still a
member of the enlarged system. Kleene's replacement rule applies to a
numerical call in a closed application of the fixed function letters.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.FunctionTerms
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance witnessReplacementISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem derives_mono {d z : M} (hm : ∀ c, memberAt d c → memberAt z c) (p : M) :
    derives d p → derives z p := by
  induction p using ISigma1.sigma1_order_induction
  · let A : 𝚷₁.Semiformula M 2 := deductionTest.pi.rew Rew.emb
    let B : 𝚺₁.Semiformula M 2 := deductionTest.sigma.rew Rew.emb
    exact ⟨.mkSigma “p. !A.val p &d → !B.val p &z”,by intro v; simp [A,B]⟩
  case ind p ih =>
    intro hp
    apply (derives_rule z p).mpr
    rcases (derives_rule d p).mp hp with hi | ⟨s,hs,hn,hd⟩ | ⟨s,hs,t,ht,hn,hds,hdt⟩
    · exact .inl ⟨hm _ hi.1,hi.2⟩
    · exact .inr (.inl ⟨s,hs,hn,ih s hs hd⟩)
    · exact .inr (.inr ⟨s,hs,t,ht,hn,ih s hs hds,ih t ht hdt⟩)

theorem proves_mono {d z c : M} (hm : ∀ r, memberAt d r → memberAt z r) (hc : provesNumber d c) :
    provesNumber z c := by
  obtain ⟨p,hp,hr⟩ := hc
  exact ⟨p,derives_mono hm p hp,hr⟩

theorem deductionNumber_root (c s t : M) : coordinate 0 (deductionNumber c s t)=c := by
  have he : deductionNumber c s t=unaryApplicationNumber c s*power 5 t := by
    rw [deductionNumber,unaryApplicationNumber,mul_assoc]
  have ht := coordinate_prime_power (0:M) 2 t
  rw [primeAt_two,ite_eq_right (by norm_num : (0:M)≠2)] at ht
  rw [he,coordinate_mul 0 (unaryApplicationNumber_pos _ _) (power_pos _ _ (by norm_num)),application_head,ht,add_zero]

theorem proves_binary {z c d e : M} (hd : provesNumber z d) (he : provesNumber z e) (h : binaryStep c d e) :
    provesNumber z c := by
  obtain ⟨s,hs,hsr⟩ := hd
  obtain ⟨t,ht,htr⟩ := he
  exact ⟨_,RightSideReplacement.derive_binary hs ht (by rwa [hsr,htr]),deductionNumber_root c s t⟩

def closedTerm (t : M) : Prop := term t ∧ ∀ v, letter 25 v → substitutionValue v 23 t=t

theorem closed_numeral (n : M) : closedTerm (numeralValue n) :=
  ⟨GroundSection.numeral_term n, fun v hv => IdentitySystem.substitution_numeral v 23 n hv ((term_iff _).mpr (.inl rfl))⟩

theorem closed_app {f : M} (hf : letter 29 f) (args : List M) (hx : ∀ t∈args, closedTerm t) :
    closedTerm (app f args) := by
  have ha (t : M) (h : t∈args) := (hx t h).1
  refine ⟨app_term hf args ha,?_⟩
  intro v hv
  rw [substitution_app v 23 f args hv ((term_iff _).mpr (.inl rfl)) hf ha]
  apply congrArg (app f)
  calc
    args.map (substitutionValue v 23) = args.map id := List.map_congr_left fun a h => (hx a h).2 v hv
    _ = args := List.map_id _

theorem closed_equation {l r : M} (hl : closedTerm l) (hr : closedTerm r) : closedEq (equationNumber l r) := by
  refine ⟨equation_ok hl.1 hr.1,?_⟩
  intro v _ ho
  apply ho.2.2
  rw [substitution_equation v 23 l r ho.1 ((term_iff _).mpr (.inl rfl)) hl.1 hr.1,hl.2 v ho.1,hr.2 v ho.1]

theorem numeral_is_code (n : M) : numeralCode (numeralValue n) :=
  ⟨n,FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr (numeral_lower n),rfl⟩

theorem numerical_equation {f : M} (hf : letter 29 f) (args : List M) (ha : ∀ t∈args, numeralCode t) (y : M) :
    numericalEq (equationNumber (app f args) (numeralValue y)) := by
  have ht (t : M) (h : t∈args) : term t := by
    obtain ⟨n,_,hr⟩ := ha t h
    exact hr ▸ GroundSection.numeral_term n
  exact ⟨equation_ok (app_term hf args ht) (GroundSection.numeral_term y),
    by rw [equation_left]; exact app_numerical hf args ha,by rw [equation_right]; exact numeral_is_code y⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.FunctionTerms
