/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneRightWitnessDeductionPA
public import CategoricalEssentialIncompleteness.V46BoundedHistoryCertificates

/-! # A unary principal equation for the witness system

For an internal program number `i`, append the equation
`F(v) = g(numeral i,v)`. A successful certificate at `i,x,y` yields
a Df13 deduction whose Df15 output is `y`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
open KleeneEquational.Arithmetic FunctionTerms

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance reverseAdapterISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def adapterRow (L : Letters M) (f i v : M) : M := equationNumber (app f [v]) (chiefCall L (numeralValue i) v)

def adapterSystem (d : M) (L : Letters M) (f i : M) : M :=
  appendField (system d L) (adapterRow L f i (var 0))

theorem app_single (f t : M) (hf : letter 29 f) : app f [t]=unaryApplicationNumber f t := by
  change appendField (power 2 f) t=unaryApplicationNumber f t
  rw [appendField,length_power (letter_pos (by decide : 0<29) hf),primeAt_one]
  rfl

theorem adapterRow_ok (L : Letters M) {f v : M} (hf : letter 29 f) (i : M) (hv : term v) :
    equationOK (adapterRow L f i v) :=
  equation_ok (app_term hf [v] (by simp [hv])) (chief_term L (GroundSection.numeral_term i) hv)

theorem adapter_members (L : Letters M) {d f : M} (hd : systemOK d) (hf : letter 29 f) (i q : M) :
    memberAt (adapterSystem d L f i) q ↔ memberAt (system d L) q ∨ q=adapterRow L f i (var 0) :=
  memberAt_appendField (system_ok L hd) (adapterRow_ok L hf i (var_term 0)) q

theorem adapter_system (L : Letters M) {d f : M} (hd : systemOK d) (hf : letter 29 f) (i : M) :
    systemOK (adapterSystem d L f i) := systemOK_appendField (system_ok L hd) (adapterRow_ok L hf i (var_term 0))

theorem adapter_principal (L : Letters M) {d f : M} (hd : systemOK d) (hf : letter 29 f) (i : M) :
    principalFunction (adapterSystem d L f i)=f := by
  rw [adapterSystem,principalFunction,finalEquation_appendField (system_ok L hd).1
    (equationOK_pos (adapterRow_ok L hf i (var_term 0))),adapterRow,equation_left]
  exact app_head hf _ (by simp [var_term])

theorem adapter_instance (L : Letters M) {f z : M} (hf : letter 29 f) (i x : M)
    (hm : memberAt z (adapterRow L f i (var 0))) : provesNumber z (adapterRow L f i (numeralValue x)) := by
  obtain ⟨p,hp,hr⟩ := proves_member hm
  obtain ⟨hq,hqr⟩ := InstantiatedDeductions.instantiateProof_correct hp (var_letter 0) x
  let v := (var 0 : M)
  have hv := var_term (M := M) 0
  have hx := GroundSection.numeral_term x
  have hi := GroundSection.numeral_term i
  have hs : substitutionValue v (numeralValue x) (app f [v])=app f [numeralValue x] := by
    rw [substitution_app v (numeralValue x) f [v] (var_letter 0) hx hf (by simp [v,hv])]
    simp only [List.map_cons,List.map_nil,substitutionValue_self]
  refine ⟨_,hq,hqr.trans ?_⟩
  rw [hr]
  change substitutionValue v (numeralValue x) (equationNumber (app f [v]) (chiefCall L (numeralValue i) v))=_
  rw [substitution_equation _ _ _ _ (var_letter 0) hx (app_term hf [v] (by simp [v,hv])) (chief_term L hi hv),
    hs,substitute_chief L (var_letter 0) hx hi hv,IdentitySystem.substitution_numeral _ _ i (var_letter 0) hx,
    substitutionValue_self]
  rfl

theorem adapter_positive (L : Letters M) {d f : M} (hd : systemOK d) (hf : letter 29 f) (i x y w : M)
    (hw : provesNumber d (equationNumber (checkCall L (numeralValue i) (numeralValue x) (numeralValue y)
      (numeralValue w)) (numeralValue 1))) :
    provesNumber (adapterSystem d L f i) (equationNumber (app f [numeralValue x]) (numeralValue y)) := by
  let ni := numeralValue i
  let nx := numeralValue x
  let ny := numeralValue y
  let call := chiefCall L ni nx
  let z := adapterSystem d L f i
  have hc : provesNumber z (equationNumber call ny) :=
    proves_mono (fun q h => (adapter_members L hd hf i q).mpr (.inl h)) (successful_deduction L hd i x y w hw)
  have hrow : memberAt z (adapterRow L f i (var 0)) := (adapter_members L hd hf i _).mpr (.inr rfl)
  have ha : provesNumber z (equationNumber (app f [nx]) call) := adapter_instance L hf i x hrow
  have hl : closedTerm (app f [nx]) := closed_app hf [nx] (by simp [nx,closed_numeral])
  have hr : closedTerm call := closed_app L.chief_letter [ni,nx] (by simp [ni,nx,closed_numeral])
  have hn : numericalEq (equationNumber call ny) :=
    numerical_equation L.chief_letter [ni,nx] (by simp [ni,nx,numeral_is_code]) y
  have h := RightSideReplacement.replace_whole_right (equationNumber (app f [nx]) call) (equationNumber call ny)
    (closed_equation hl hr) hn (by rw [equation_left,equation_right])
  simpa only [equation_left,equation_right] using proves_binary ha hc h

theorem adapter_conclusion (L : Letters M) {d f : M} (hd : systemOK d) (hf : letter 29 f) (i x y p : M)
    (hr : coordinate 0 p=equationNumber (app f [numeralValue x]) (numeralValue y)) :
    principalConclusion (adapterSystem d L f i) x p ∧ rawOutputGraph.val.Evalb ![p,y] := by
  have h : principalConclusion (adapterSystem d L f i) x p := by
    rw [principalConclusion,adapter_principal L hd hf i,hr,equation_right,app_single f (numeralValue x) hf]
    exact ⟨hf,rfl,numeral_is_code y⟩
  exact ⟨h,(principalConclusion_output h y).mpr (by rw [hr,equation_right])⟩

theorem adapter_accepts_witness (L : Letters M) {d f : M} (hd : systemOK d) (hf : letter 29 f) (i x y w : M)
    (hw : provesNumber d (equationNumber (checkCall L (numeralValue i) (numeralValue x) (numeralValue y)
      (numeralValue w)) (numeralValue 1))) :
    ∃ p : M, accepted (adapterSystem d L f i) x p ∧
      coordinate 0 p=equationNumber (app f [numeralValue x]) (numeralValue y) ∧ rawOutputGraph.val.Evalb ![p,y] := by
  obtain ⟨p,hp,hr⟩ := adapter_positive L hd hf i x y w hw
  obtain ⟨hc,ho⟩ := adapter_conclusion L hd hf i x y p hr
  exact ⟨p,⟨hp,hc⟩,hr,ho⟩

def positiveChecker (d : M) (L : Letters M) : Prop :=
  ∀ i x y w : M, BoundedHistoryCertificates.matrix.val.Evalb ![w,i,x,y] →
    provesNumber d (equationNumber (checkCall L (numeralValue i) (numeralValue x) (numeralValue y) (numeralValue w))
      (numeralValue 1))

theorem adapter_accepts_history (L : Letters M) {d f : M} (hd : systemOK d) (hf : letter 29 f)
    (hcheck : positiveChecker d L) {i x y : M} (hh : UniformTrace.graph.val.Evalb ![i,x,y]) :
    ∃ p : M, accepted (adapterSystem d L f i) x p ∧
      coordinate 0 p=equationNumber (app f [numeralValue x]) (numeralValue y) ∧ rawOutputGraph.val.Evalb ![p,y] := by
  obtain ⟨w,hw⟩ := (BoundedHistoryCertificates.matrix_eval i x y).mp hh
  exact adapter_accepts_witness L hd hf i x y w (hcheck i x y w hw)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
