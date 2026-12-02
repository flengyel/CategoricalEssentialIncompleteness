/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneNumberingComparison
public import CategoricalEssentialIncompleteness.V46ExponentialPairingPrimrec

/-! # The parameter theorem for two input pairings

The evaluator uses the Foundation pairing. A fixed program on the right-nested
pair of `e`, `a`, and `x` runs program `e` on the exponential pair of `a` and `x`.
Two applications of the parameter function specialize this program as in Lemma 6.1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
namespace CategoricalEssentialIncompleteness.V46.CertificateParameters

def nativePair : 𝚺₁.Semisentence 3 := .mkSigma “p e x. !pairDef.val p e x”

def nativeTemplate : Graph := let H := UniformTrace.graph
  .mkSigma “p y. ∃ r x e a z, !pairDef.val p r x ∧ !pairDef.val r e a ∧
    !pairDef.val z a x ∧ !H.val e z y”

def adapter : Graph := let H := UniformTrace.graph
  let E := ExponentialPairing.graph
  .mkSigma “p y. ∃ e r a x z, !pairDef.val p e r ∧ !pairDef.val r a x ∧
    !E.val z a x ∧ !H.val e z y”

def adapterIndex := SyntacticSearch.searchIndex adapter

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺₁) inferInstance

theorem nativeTemplate_eval (p y : M) : nativeTemplate.val.Evalb ![p,y] ↔
    UniformTrace.graph.val.Evalb ![π₁ (π₁ p),⟪π₂ (π₁ p),π₂ p⟫,y] := by
  obtain ⟨r,x,rfl⟩ : ∃ r x : M, p = ⟪r,x⟫ := ⟨_,_,(pair_unpair p).symm⟩
  obtain ⟨e,a,rfl⟩ : ∃ e a : M, r = ⟪e,a⟫ := ⟨_,_,(pair_unpair r).symm⟩
  simp [nativeTemplate]

theorem adapter_eval (p y : M) : adapter.val.Evalb ![p,y] ↔
    UniformTrace.graph.val.Evalb ![π₁ p,ExponentialPairing.code (π₁ (π₂ p)) (π₂ (π₂ p)),y] := by
  obtain ⟨e,r,rfl⟩ : ∃ e r : M, p = ⟪e,r⟫ := ⟨_,_,(pair_unpair p).symm⟩
  obtain ⟨a,x,rfl⟩ : ∃ a x : M, r = ⟪a,x⟫ := ⟨_,_,(pair_unpair r).symm⟩
  simp [adapter]

/-- The standard search program for a provably functional graph, with arbitrary
internal input and output. -/
theorem search_graph (B : Graph) (hb : 𝗣𝗔 ⊢ functionalSentence B) (x y : M) :
    UniformTrace.graph.val.Evalb ![(SyntacticSearch.searchIndex B : M),x,y] ↔
      B.val.Evalb ![x,y] := by
  have hc := canonicalPartrecGraphFormula_eval_iff_eventualGraph (M := M)
    (SyntacticSearch.searchIndex B) x y
  simp only [numeral_eq_natCast_app] at hc
  have h := consequence_iff.mp
    (Theory.Proof.sound (SyntacticSearch.search_uniform_of_functional 𝗣𝗔 B hb)) M inferInstance
  rw [models_iff,uniformSentence_eval] at h
  exact hc.trans (h x y)

def nativeParameter (e a : M) : M :=
  UniformTrace.templateIndex (SyntacticSearch.searchIndex nativeTemplate) ⟪e,a⟫

def specialize (e a : M) : M := nativeParameter (nativeParameter (adapterIndex : M) e) a

end Models

theorem nativeTemplate_functional : 𝗣𝗔 ⊢ functionalSentence nativeTemplate := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y z hy hz
  exact UniformTrace.output_unique _ _ y z ((nativeTemplate_eval p y).mp hy) ((nativeTemplate_eval p z).mp hz)

theorem adapter_functional : 𝗣𝗔 ⊢ functionalSentence adapter := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y z hy hz
  exact UniformTrace.output_unique _ _ y z ((adapter_eval p y).mp hy) ((adapter_eval p z).mp hz)

def nativeGraph : 𝚺₁.Semisentence 3 :=
  let T := UniformTrace.templateIndexGraph (SyntacticSearch.searchIndex nativeTemplate)
  .mkSigma “j e a. ∃ p, !pairDef.val p e a ∧ !T.val j p”

def specializationGraph : 𝚺₁.Semisentence 3 :=
  .mkSigma “j e a. ∃ d, !nativeGraph.val d !!adapterIndex e ∧ !nativeGraph.val j d a”

theorem native_primrec : Primrec₂ (nativeParameter : ℕ → ℕ → ℕ) :=
  (UniformTrace.templateIndex_primrec _).comp SyntacticSyntax.NatVectors.pair_primrec

theorem specialize_primrec : Primrec₂ (specialize : ℕ → ℕ → ℕ) :=
by
  have h : Primrec (fun p : ℕ × ℕ => nativeParameter adapterIndex p.1) :=
    native_primrec.comp (Primrec.const _) Primrec.fst
  have hr : Primrec (fun p : ℕ × ℕ => nativeParameter (nativeParameter adapterIndex p.1) p.2) :=
    native_primrec.comp h Primrec.snd
  exact hr.of_eq fun p => by simp only [specialize,natCast_nat]

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺₁) inferInstance

@[simp] theorem nativeGraph_eval (j e a : M) : nativeGraph.val.Evalb ![j,e,a] ↔ j = nativeParameter e a := by
  simp [nativeGraph,nativeParameter]

@[simp] theorem specializationGraph_eval (j e a : M) :
    specializationGraph.val.Evalb ![j,e,a] ↔ j = specialize e a := by
  simp [specializationGraph,specialize,numeral_eq_natCast_app]

theorem native_eval (e a x y : M) :
    UniformTrace.graph.val.Evalb ![nativeParameter e a,x,y] ↔
      UniformTrace.graph.val.Evalb ![e,⟪a,x⟫,y] := by
  have h := UniformTrace.template_search_graph nativeTemplate nativeTemplate_functional ⟪e,a⟫ x y
  simpa only [nativeParameter,nativeTemplate_eval,pi₁_pair,pi₂_pair] using h

theorem specialize_eval (e a x y : M) :
    UniformTrace.graph.val.Evalb ![specialize e a,x,y] ↔
      UniformTrace.graph.val.Evalb ![e,ExponentialPairing.code a x,y] := by
  rw [specialize,native_eval,native_eval]
  have h := (search_graph adapter adapter_functional ⟪e,⟪a,x⟫⟫ y).trans (adapter_eval _ _)
  simpa only [adapterIndex,pi₁_pair,pi₂_pair] using h

theorem specialize_natCast (e a : ℕ) : ((specialize e a : ℕ) : M) = specialize (e : M) (a : M) := by
  have h := bold_sigma_one_completeness' (M := M) specializationGraph.sigma_prop
    ((specializationGraph_eval (specialize e a) e a).mpr rfl)
  rw [numeral_eq_natCast] at h
  have hv : Nat.cast ∘ (![specialize e a,e,a] : Fin 3 → ℕ) =
      ![((specialize e a : ℕ) : M),(e : M),(a : M)] := by
    funext i
    fin_cases i <;> rfl
  exact (specializationGraph_eval _ _ _).mp (hv ▸ h)

end Models

theorem nativePair_PA : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence nativePair := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,KleeneComputation.pairingSentence,nativePair]
  rintro _ e x f z rfl he
  exact CodedObjectMembership.pair_eq_pair_iff e x f z |>.mp he

theorem parameter_PA : 𝗣𝗔 ⊢ KleeneComputation.parameterSentence UniformTrace.graph nativePair nativeGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,KleeneComputation.parameterSentence,nativePair]
  rintro e a _ _ x y rfl rfl
  exact native_eval e a x y

end CategoricalEssentialIncompleteness.V46.CertificateParameters
