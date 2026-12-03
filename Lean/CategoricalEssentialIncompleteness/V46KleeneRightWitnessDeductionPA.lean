/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneRightWitnessEquationsPA

/-! # Deriving the output from a successful equational check

The first application of Df10 replaces the numerical checker call in
the third argument of the guard. The second application replaces the
whole right side by the resulting numeral. Both replacements use the
original prime-power deductions and the bounds of Df10.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
open KleeneEquational.Arithmetic FunctionTerms

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance rightWitnessDeductionISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem plug_guard (L : Letters M) (i x y t : M) (ht : term t) :
    substitutionValue 25 t (guardCall L (numeralValue i) (numeralValue x) 25 (numeralValue y))=
      guardCall L (numeralValue i) (numeralValue x) t (numeralValue y) := by
  have hv : letter 25 (25:M) := ⟨0, FFL.FirstOrder.Arithmetic.zero_le _,(Rules.symbolValue_zero _ _).symm⟩
  have hvar : term (25:M) := (term_iff _).mpr (.inr (.inl hv))
  rw [substitute_guard L hv ht (GroundSection.numeral_term i) (GroundSection.numeral_term x) hvar
    (GroundSection.numeral_term y),IdentitySystem.substitution_numeral _ _ i hv ht,
    IdentitySystem.substitution_numeral _ _ x hv ht,IdentitySystem.substitution_numeral _ _ y hv ht,
    substitutionValue_self]

private theorem marked_guard (L : Letters M) (i x y : M) :
    occurs (guardCall L (numeralValue i) (numeralValue x) 25 (numeralValue y)) 25 := by
  have hv : letter 25 (25:M) := ⟨0,FFL.FirstOrder.Arithmetic.zero_le _,(Rules.symbolValue_zero _ _).symm⟩
  have hvar : term (25:M) := (term_iff _).mpr (.inr (.inl hv))
  have hz : term (21:M) := (term_iff _).mpr (.inl rfl)
  have arg (b : M) (hb : term b) :
      coordinate 3 (guardCall L (numeralValue i) (numeralValue x) b (numeralValue y))=b := by
    let args : List M := [numeralValue i,numeralValue x,b,numeralValue y]
    have hlen : 2<args.length := by simp [args]
    have he := app_argument L.guard_letter args (by simp [args,GroundSection.numeral_term,hb]) 2 hlen
    have atTwo : args[2]=b := rfl
    rw [atTwo] at he
    simpa only [show (2+1 : ℕ)=3 by decide, Nat.cast_ofNat, guardCall, args] using he
  refine ⟨hv,.inl (guard_term L (GroundSection.numeral_term i) (GroundSection.numeral_term x) hvar
    (GroundSection.numeral_term y)),?_⟩
  rw [plug_guard L i x y 21 hz]
  intro h
  have he : (21:M)=25 := (arg 21 hz).symm.trans ((congrArg (coordinate 3) h).trans (arg 25 hvar))
  norm_num at he

theorem successful_deduction (L : Letters M) {d : M} (hd : systemOK d) (i x y w : M)
    (hw : provesNumber d (equationNumber (checkCall L (numeralValue i) (numeralValue x) (numeralValue y)
      (numeralValue w)) (numeralValue 1))) :
    provesNumber (system d L) (equationNumber (chiefCall L (numeralValue i) (numeralValue x)) (numeralValue y)) := by
  let ni := numeralValue i
  let nx := numeralValue x
  let ny := numeralValue y
  let nw := numeralValue w
  let one := numeralValue (1:M)
  let c := checkCall L ni nx ny nw
  let f := chiefCall L ni nx
  let g (b : M) := guardCall L ni nx b ny
  let z := system d L
  have hp : memberAt z (principalSchema L var) := (system_members L hd _).mpr (.inr rfl)
  have hg : memberAt z (guardSchema L var) := (system_members L hd _).mpr (.inl (.inr rfl))
  have hc : provesNumber z (equationNumber c one) :=
    proves_mono (fun r h => (system_members L hd r).mpr (.inl (.inl h))) hw
  have hs : provesNumber z (equationNumber f (g c)) := principal_instance L hp i x y w
  have hguard : provesNumber z (equationNumber (g one) ny) := guard_instance L hg i x y
  have cclosed : closedTerm c := closed_app L.checker_letter [ni,nx,ny,nw] (by simp [ni,nx,ny,nw,closed_numeral])
  have fclosed : closedTerm f := closed_app L.chief_letter [ni,nx] (by simp [ni,nx,closed_numeral])
  have gclosed (b : M) (h : closedTerm b) : closedTerm (g b) :=
    closed_app L.guard_letter [ni,nx,b,ny] (by simp [ni,nx,ny,closed_numeral,h])
  have hnumC : numericalEq (equationNumber c one) :=
    numerical_equation L.checker_letter [ni,nx,ny,nw] (by simp [ni,nx,ny,nw,numeral_is_code]) 1
  have hnumG : numericalEq (equationNumber (g one) ny) :=
    numerical_equation L.guard_letter [ni,nx,one,ny] (by simp [ni,nx,one,ny,numeral_is_code]) y
  have hvar : term (25:M) := (marked_guard L i x y).1 |> fun h => (term_iff _).mpr (.inr (.inl h))
  have hstep : binaryStep (equationNumber f (g one)) (equationNumber f (g c)) (equationNumber c one) := by
    apply (RightSideReplacement.binaryStep_iff _ _ _).mpr
    simp only [equation_left,equation_right]
    refine ⟨hnumC,closed_equation fclosed (gclosed c cclosed),?_,g 25,
      guard_term L (GroundSection.numeral_term i) (GroundSection.numeral_term x) hvar (GroundSection.numeral_term y),
      marked_guard L i x y,plug_guard L i x y c cclosed.1,plug_guard L i x y one (GroundSection.numeral_term 1)⟩
    trivial
  have hmid := proves_binary hs hc hstep
  have hlast := RightSideReplacement.replace_whole_right (equationNumber f (g one)) (equationNumber (g one) ny)
    (closed_equation fclosed (gclosed one (closed_numeral 1))) hnumG (by rw [equation_left,equation_right])
  simpa only [equation_left,equation_right] using proves_binary hmid hguard hlast

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
