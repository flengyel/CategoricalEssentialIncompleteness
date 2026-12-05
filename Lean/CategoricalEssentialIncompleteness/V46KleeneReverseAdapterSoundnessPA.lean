/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneGuardAxiomSoundnessPA
public import CategoricalEssentialIncompleteness.V46KleeneReverseAdapterIndexPA

/-! # The unary principal equation and the least accepted deduction

For each index in a model of PA the extra unary letter denotes the section
of the total history interpretation at that index. Every accepted deduction
then has the same value as its principal term. Choosing a default outside
a proposed output excludes that output on a divergent input. The positive
certificate construction and bounded least-number principle identify the
literal least-code computation graph.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
namespace GuardInterpretation
open FiniteSignature FunctionTerms KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance unaryGateISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def unaryFormula (d i : M) : ArithmeticSemiformula M 2 :=
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  let V : ArithmeticSemiformula M 4 := Rew.emb ▹ WitnessGuard.value
  “o a. ∃ x, !N.val x a 0 ∧ !V o &d &i x”

theorem unaryFormula_eval (d i o a : M) : (unaryFormula d i).Eval ![o,a] id ↔
    WitnessGuard.value.Evalb ![o,d,i,nth a 0] := by
  simp [unaryFormula,numeral_eq_natCast_app]

def unaryMeaning (f : ℕ) (d i : M) : Meaning M :=
  meaningOfGraph (functionLetter f) 1 (unaryFormula d i) (fun a => by
    simpa only [unaryFormula_eval] using WitnessGuard.value_unique d i (nth a 0))

theorem unaryMeaning_value (f : ℕ) (d i a : M) :
    WitnessGuard.value.Evalb ![(unaryMeaning f d i).apply a,d,i,nth a 0] :=
  (unaryFormula_eval _ _ _ _).mp (((unaryMeaning f d i).defined _ _).mpr rfl)

def adapterSignature (p g c f : ℕ) (d i : M) (helpers : List (Meaning M)) : List (Meaning M) :=
  signature p g c d (unaryMeaning f d i :: helpers)

private theorem select_adapter (p g c f : ℕ) (d i : M) (helpers : List (Meaning M)) (a : M → M) :
    dispatch (adapterSignature p g c f d i helpers) (functionLetter f : M) 2 a =
      (unaryMeaning f d i).apply (slots 1 a) := by
  change (if (functionLetter f : M)=(functionLetter p : M) ∧ (2:M)=((2+1:ℕ):M) then _ else
    if (functionLetter f : M)=(functionLetter g : M) ∧ (2:M)=((4+1:ℕ):M) then _ else
    if (functionLetter f : M)=(functionLetter c : M) ∧ (2:M)=((4+1:ℕ):M) then _ else
    if (functionLetter f : M)=(functionLetter f : M) ∧ (2:M)=((1+1:ℕ):M) then _ else _) = _
  rw [ite_eq_right (by norm_num),ite_eq_right (by norm_num),ite_eq_right (by norm_num),ite_eq_left (by norm_num)]
  rfl

section Fixed
variable (p g c f : ℕ) (d i : M) (helpers : List (Meaning M))
local notation "L" => RightWitness.standard (M := M) p g c
local notation "F" => (functionLetter f : M)
local notation "S" => adapterSignature p g c f d i helpers
local notation "I" => interpretation S

theorem adapter_call_value (s t : M) (ht : term t) :
    (I).value s (app F [t])=(unaryMeaning f d i).apply ?[(I).value s t] := by
  have h := value_at_letter S s F (letter_cast 29 f) [t] (by simp [ht]) (unaryMeaning f d i).apply
    (by simpa using select_adapter p g c f d i helpers)
  simpa [vector] using h

theorem adapter_schema_satisfied : satisfies I (RightWitness.adapterRow L F i (var 0)) := by
  intro s
  simp only [RightWitness.adapterRow,equation_left,equation_right]
  rw [adapter_call_value p g c f d i helpers s _ (var_term 0)]
  unfold adapterSignature
  rw [chief_value p g c d (unaryMeaning f d i :: helpers) s _ _ (GroundSection.numeral_term i) (var_term 0),
    numeral_value]
  let v := (interpretation (signature p g c d (unaryMeaning f d i :: helpers))).value s (var 0)
  change (unaryMeaning f d i).apply ?[v]=(principal (functionLetter p) d).apply ?[i,v]
  apply (WitnessGuard.value_unique d i v).unique
  · simpa only [nth_adjoin_zero] using unaryMeaning_value f d i (?[v] : M)
  · simpa only [nth_adjoin_zero,nth_adjoin_one] using principal_value (functionLetter p) d (?[i,v] : M)

theorem adapter_members_satisfied (hgc : g≠c) {base : M} (hb : systemOK base)
    (hbase : ∀ q : M, memberAt base q → satisfies I q) (e : M)
    (he : memberAt (RightWitness.adapterSystem base L F i) e) : satisfies I e := by
  rcases (RightWitness.adapter_members L hb (letter_cast 29 f) i e).mp he with h | rfl
  · exact system_members_satisfied p g c d (unaryMeaning f d i :: helpers) hgc hb hbase e h
  · exact adapter_schema_satisfied p g c f d i helpers

/-- Every Df13 deduction of a principal numerical equation gives the value of
the completed history function in the interpretation with default d. -/
theorem accepted_adapter_value (hgc : g≠c) {base : M} (hb : systemOK base)
    (hbase : ∀ q : M, memberAt base q → satisfies I q) {x y w : M}
    (hw : accepted (RightWitness.adapterSystem base L F i) x w) (hy : rawOutputGraph.val.Evalb ![w,y]) :
    WitnessGuard.value.Evalb ![y,d,i,x] := by
  have h := accepted_value S _ x w y (0:M)
    (adapter_members_satisfied p g c f d i helpers hgc hb hbase) hw hy
  rw [RightWitness.adapter_principal L (f := F) hb (letter_cast 29 f) i,
    ← RightWitness.app_single F (numeralValue x) (letter_cast 29 f),
    adapter_call_value p g c f d i helpers 0 _ (GroundSection.numeral_term x),numeral_value] at h
  have hv := unaryMeaning_value f d i (?[x] : M)
  simpa only [h,nth_adjoin_zero] using hv

theorem computation_adapter_value (hgc : g≠c) {base : M} (hb : systemOK base)
    (hbase : ∀ q : M, memberAt base q → satisfies I q) {x y : M}
    (hg : computationGraph.val.Evalb ![RightWitness.adapterSystem base L F i,x,y]) :
    WitnessGuard.value.Evalb ![y,d,i,x] := by
  obtain ⟨w,hw,hy⟩ := (computationGraph_eval _ _ _).mp hg
  exact accepted_adapter_value p g c f d i helpers hgc hb hbase hw.1 hy

end Fixed

/-- The unary adapter has an internal index i. The only system-specific
semantic condition is the truth of the original checker equations in the
extended interpretation at each default. -/
theorem history_of_native_adapter (p g c f : ℕ) (hgc : g≠c) {base i x y : M} (hb : systemOK base)
    (helpers : M → List (Meaning M)) (hbase : ∀ d q : M, memberAt base q →
      satisfies (interpretation (adapterSignature p g c f d i (helpers d))) q)
    (hg : computationGraph.val.Evalb ![RightWitness.adapterSystem base (RightWitness.standard p g c)
      (functionLetter f:M) i,x,y]) : UniformTrace.graph.val.Evalb ![i,x,y] :=
  (WitnessGuard.every_default i x y).mpr (fun d =>
    computation_adapter_value p g c f d i (helpers d) hgc hb (hbase d) hg)

/-- A positive checker deduction gives a successful code. PA chooses the
least successful code, and soundness identifies its Df15 output. -/
theorem native_adapter_iff (p g c f : ℕ) (hgc : g≠c) {base i x y : M} (hb : systemOK base)
    (hcheck : RightWitness.positiveChecker base (RightWitness.standard p g c))
    (helpers : M → List (Meaning M)) (hbase : ∀ d q : M, memberAt base q →
      satisfies (interpretation (adapterSignature p g c f d i (helpers d))) q) :
    computationGraph.val.Evalb ![RightWitness.adapterSystem base (RightWitness.standard p g c)
      (functionLetter f:M) i,x,y] ↔ UniformTrace.graph.val.Evalb ![i,x,y] := by
  constructor
  · exact history_of_native_adapter p g c f hgc hb helpers hbase
  · intro hh
    obtain ⟨w,hw,_,_⟩ := RightWitness.adapter_accepts_history (RightWitness.standard p g c) hb
      (letter_cast 29 f) hcheck hh
    obtain ⟨v,hv⟩ := (computation_domain _ x).mpr ⟨w,hw⟩
    have hvh := history_of_native_adapter p g c f hgc hb helpers hbase hv
    exact UniformTrace.output_unique i x v y hvh hh ▸ hv

theorem native_adapter_index_iff (b p g c f : ℕ) (hgc : g≠c) {j i x y : M} (hb : systemOK (b:M))
    (hcheck : RightWitness.positiveChecker (b:M) (RightWitness.standard p g c))
    (helpers : M → List (Meaning M)) (hbase : ∀ d q : M, memberAt (b:M) q →
      satisfies (interpretation (adapterSignature p g c f d i (helpers d))) q)
    (hj : (RightWitness.adapterIndexGraph b p g c f).val.Evalb ![j,i]) :
    computationGraph.val.Evalb ![j,x,y] ↔ UniformTrace.graph.val.Evalb ![i,x,y] := by
  rw [(RightWitness.adapterIndexGraph_eval _ _ _ _ _ _ _).mp hj]
  exact native_adapter_iff p g c f hgc hb hcheck helpers hbase

theorem standard_adapter_index_iff (b p g c f i : ℕ) (hgc : g≠c) (x y : M) (hb : systemOK (b:M))
    (hcheck : RightWitness.positiveChecker (b:M) (RightWitness.standard p g c))
    (helpers : M → List (Meaning M)) (hbase : ∀ d q : M, memberAt (b:M) q →
      satisfies (interpretation (adapterSignature p g c f d (i:M) (helpers d))) q) :
    computationGraph.val.Evalb ![(RightWitness.adapterIndex b p g c f i:M),x,y] ↔
      UniformTrace.graph.val.Evalb ![(i:M),x,y] := by
  rw [← RightWitness.adapter_cast b p g c f i]
  exact native_adapter_iff p g c f hgc hb hcheck helpers hbase

end Models

end GuardInterpretation
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
