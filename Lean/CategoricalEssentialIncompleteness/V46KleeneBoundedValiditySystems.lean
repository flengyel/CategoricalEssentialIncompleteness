/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedValidityCut
public import CategoricalEssentialIncompleteness.V46KleeneFiniteInstancesPA
public import CategoricalEssentialIncompleteness.V46KleeneGroundSectionPA

/-! # A principal system realizing a prescribed set of small equations

For each function letter, place a well-formed equation beyond the cutoff
in the last position. Internal induction appends all prescribed equations
through the cutoff. The large final row determines the principal letter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedValidity
open KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance boundedValiditySystemSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def principalRow (p h : M) : M := equationNumber (FunctionTerms.app p [21]) (numeralValue (h+1))

theorem principalRow_facts {p : M} (hp : letter 29 p) (h : M) :
    equationOK (principalRow p h) ∧ h<principalRow p h ∧ coordinate 0 (coordinate 1 (principalRow p h))=p := by
  have zero : term (21:M) := (term_iff _).mpr (.inl rfl)
  have arg : ∀ t∈([21]:List M), term t := by simpa using zero
  have lhs := FunctionTerms.app_term hp _ arg
  have eq : equationOK (principalRow p h) := FunctionTerms.equation_ok lhs (GroundSection.numeral_term _)
  have right : coordinate 2 (principalRow p h)=numeralValue (h+1) := equation_right _ _
  have large := coordinate_lt (equationOK_pos eq) (2:M)
  rw [right] at large
  refine ⟨eq,((lt_add_one h).trans_le (numeral_lower _)).trans large,?_⟩
  rw [principalRow,equation_left]
  exact FunctionTerms.app_head hp _ arg

def partialRows (z A l k : M) : Prop :=
  systemOK z ∧ ∀ c≤l, memberAt z c ↔ equationOK c ∧ c∈A ∧ c<k

private theorem partial_rows_exists (A l high : M) (he : equationOK high) (hl : l<high) (k : M) :
    ∃ z : M, partialRows z A l k := by
  induction k using ISigma1.sigma1_succ_induction
  · let S : 𝚺₁.Semiformula M 1 := systemTest.sigma.rew Rew.emb
    let D : 𝚺₁.Semiformula M 2 := memberTest.sigma.rew Rew.emb
    let F : 𝚷₁.Semiformula M 2 := memberTest.pi.rew Rew.emb
    let E : 𝚺₀.Semiformula M 1 := BoundedTerm.equationTest.rew Rew.emb
    refine ⟨.mkSigma “k. ∃ z, !S.val z ∧ ∀ c<&l+1,
      ((!F.val z c → !E.val c ∧ c∈&A ∧ c<k) ∧ ((!E.val c ∧ c∈&A ∧ c<k) → !D.val z c))”,?_⟩
    intro v
    simp [S,D,F,E,partialRows,BoundedTerm.equation_eval,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,
      iff_iff_implies_and_implies]
  case zero =>
    refine ⟨power 2 high,(systemOK_power (equationOK_pos he)).mpr he,?_⟩
    intro c hc
    have ne := (hc.trans_lt hl).ne
    simp [memberAt_power,ne]
  case succ k ih =>
    obtain ⟨z,hz,rows⟩ := ih
    by_cases selected : equationOK k ∧ k∈A
    · refine ⟨appendField z k,systemOK_appendField hz selected.1,?_⟩
      intro c hc
      rw [memberAt_appendField hz selected.1,rows c hc,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
      by_cases eq : c=k
      · subst c
        simp [selected.1,selected.2]
      · have lt : c≤k ↔ c<k := ⟨fun h => h.lt_of_ne eq,fun h => h.le⟩
        simp [eq,lt]
    · refine ⟨z,hz,?_⟩
      intro c hc
      rw [rows c hc,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
      by_cases eq : c=k
      · subst c
        simpa using selected
      · have lt : c≤k ↔ c<k := ⟨fun h => h.lt_of_ne eq,fun h => h.le⟩
        rw [lt]

/-- There is a system with the specified principal letter whose equations of code
at most `log h` are exactly those with codes in `A` in that range. -/
theorem system_for (A p h : M) (hp : letter 29 p) :
    ∃ z : M, systemOK z ∧ principalFunction z=p ∧ agrees z A h := by
  let high := principalRow p h
  obtain ⟨he,large,head⟩ := principalRow_facts hp h
  have large' : log h<high := (log_le_self h).trans_lt large
  obtain ⟨z,hz,rows⟩ := partial_rows_exists A (log h) high he large' (log h+1)
  refine ⟨appendField z high,systemOK_appendField hz he,?_,?_⟩
  · rw [principalFunction,finalEquation_appendField hz.1 (equationOK_pos he)]
    exact head
  · intro c hc
    rw [memberAt_appendField hz he,rows c hc]
    have hlt : c<log h+1 := FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr hc
    simp [hlt]
    intro heq
    exact ((hc.trans_lt large').ne heq).elim

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedValidity
