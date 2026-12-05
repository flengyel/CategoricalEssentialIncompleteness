/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntacticSearch
public import FailureOfComposition.ConcreteAdequacy

/-! # Selection of the first coordinate of the least successful witness pair

For a semidecision program the first coordinate is the proposed output and the
second coordinate is its finite computation witness. The least successful
pair is found by PA-provable search. The resulting index depends only on the
given graph, including when the graph admits more than one output.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Encodable FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁
open CategoricalRiceShapiro.ArithmeticCode CategoricalRiceShapiro.Evaluator
open FailureOfComposition
open FailureOfComposition.ProgramGraph FailureOfComposition.ArithmeticCodeCompiler
open FailureOfComposition.ConcreteEvaluator FailureOfComposition.SigmaOneSearch
open FailureOfComposition.SigmaOneRealization FailureOfComposition.ProofSearch

namespace CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch

def candidateFirstTest (c : PCode) : Code 2 :=
  successAt c (codeUnpair₂ (Code.proj 0))
    (codePair (codeUnpair₁ (Code.proj 0)) (Code.proj 1))

/-- Return the candidate from the least successful candidate/stage pair. -/
def leastCandidateProgram (c : PCode) : PCode :=
  unaryCompile (codeBind (codeRfindPos (candidateFirstTest c)) (codeUnpair₁ (Code.proj 0)))

section Search
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻]

/-- Minimization of a total arithmetic test has a result exactly when some
candidate has a positive value. Least-number induction is internal to PA. -/
private theorem firstPositive_domain (d : Code 2) (x : M)
    (htotal : ∀ a : M, ∃ z : M, Semiformula.Evalb ![z,a,x] (code d)) :
    (∃ w : M, Semiformula.Evalb ![w,x] (code (codeRfindPos d))) ↔
      ∃ w z : M, 0 < z ∧ Semiformula.Evalb ![z,w,x] (code d) := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,((eval_codeRfindPos_iff d w ![x]).mp hw).1⟩
  · rintro ⟨w,hw⟩
    let P : M → Prop := fun w => ∃ z : M, 0 < z ∧ Semiformula.Evalb ![z,w,x] (code d)
    have hP : 𝚺₁-Predicate P := by
      refine ⟨.mkSigma “w. ∃ z, 0 < z ∧ !(Rew.emb ▹ code d) z w &x”, ?_⟩
      intro v
      simp [P, Semiformula.eval_emb]
    obtain ⟨w',hw',hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hP hw
    refine ⟨w',(eval_codeRfindPos_iff d w' ![x]).mpr ⟨hw',?_⟩⟩
    intro r hr
    obtain ⟨z,hz⟩ := htotal r
    have hz0 : z = 0 := le_antisymm
      (not_lt.mp (fun hp => hmin r hr ⟨z,hp,hz⟩)) (Arithmetic.zero_le z)
    simpa only [hz0] using hz


/-- A packed witness records a candidate and a stage accepted by c with output zero. -/
def candidateWitness (c : PCode) (x w : M) : Prop :=
  Semiformula.Evalb ![pi₂ w,(encode c:M),pair (pi₁ w) x,0]
    (evalnCertificateFormula : ArithmeticSemisentence 4)

private theorem candidateFirstTest_eval (c : PCode) (w x z : M) :
    Semiformula.Evalb ![z,w,x] (code (candidateFirstTest c)) ↔
      ((candidateWitness c x w ∧ z = 1) ∨ (¬candidateWitness c x w ∧ z = 0)) := by
  have hw : Semiformula.Evalb (w :> ![w,x]) (code (Code.proj (0 : Fin 2))) :=
    (eval_proj_iff _ _ _).mpr rfl
  exact successAt_eval c _ _ (pi₂ w) (pair (pi₁ w) x) z ![w,x]
    (eval_codeUnpair₂ _ _ _ hw)
    (eval_codePair _ _ _ _ ![w,x] (eval_codeUnpair₁ _ _ _ hw)
      ((eval_proj_iff _ _ _).mpr rfl))

private theorem candidateFirstTest_total (c : PCode) (w x : M) :
    ∃ z : M, Semiformula.Evalb ![z,w,x] (code (candidateFirstTest c)) := by
  classical
  by_cases h : candidateWitness c x w
  · exact ⟨1,(candidateFirstTest_eval c w x 1).mpr (Or.inl ⟨h,rfl⟩)⟩
  · exact ⟨0,(candidateFirstTest_eval c w x 0).mpr (Or.inr ⟨h,rfl⟩)⟩

private theorem candidateFirstTest_positive (c : PCode) (w x : M) :
    (∃ z : M, 0 < z ∧ Semiformula.Evalb ![z,w,x] (code (candidateFirstTest c))) ↔
      candidateWitness c x w := by
  simp only [candidateFirstTest_eval]
  constructor
  · rintro ⟨z,hz,(⟨h,_⟩ | ⟨_,rfl⟩)⟩
    · exact h
    · exact False.elim ((Arithmetic.lt_irrefl 0) hz)
  · intro h
    exact ⟨1,Arithmetic.zero_lt_one,Or.inl ⟨h,rfl⟩⟩

private theorem candidateFirstTest_zero (c : PCode) (w x : M) :
    Semiformula.Evalb ![0,w,x] (code (candidateFirstTest c)) ↔ ¬candidateWitness c x w := by
  rw [candidateFirstTest_eval]
  simp

private theorem leastPair_domain (c : PCode) (x : M) :
    (∃ w : M, Semiformula.Evalb ![w,x] (code (codeRfindPos (candidateFirstTest c)))) ↔
      ∃ a : M, Computes c (pair a x) 0 := by
  rw [firstPositive_domain _ x (fun w => candidateFirstTest_total c w x)]
  simp only [candidateFirstTest_positive]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨pi₁ w,(computes_iff_stage c _ 0).mpr ⟨pi₂ w,hw⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨s,hs⟩ := (computes_iff_stage c _ 0).mp ha
    refine ⟨pair a s,?_⟩
    simpa only [candidateWitness,pi₂_pair,pi₁_pair] using hs

/-- Exact witness-selection graph: select the candidate belonging to the least
successful candidate/stage pair in the arithmetic model. -/
theorem computes_leastCandidateProgram (c : PCode) (x a : M) :
    Computes (leastCandidateProgram c) x a ↔
      ∃ w : M, candidateWitness c x w ∧ (∀ r < w, ¬candidateWitness c x r) ∧ a = pi₁ w := by
  rw [leastCandidateProgram,computes_unaryCompile,eval_codeBind_iff]
  have hproj (w : M) : Semiformula.Evalb ![a,w,x] (code (codeUnpair₁ (Code.proj (0 : Fin 2)))) ↔
      a = pi₁ w := by
    have h := eval_codeUnpair₁ (Code.proj (0 : Fin 2)) w ![w,x]
      ((eval_proj_iff _ _ _).mpr rfl)
    constructor
    · intro ha
      exact eval_unique ha h
    · rintro rfl
      exact h
  simp only [hproj,eval_codeRfindPos_iff,candidateFirstTest_positive,candidateFirstTest_zero]
  exact exists_congr fun w => and_assoc

/-- Every returned candidate is accepted by the original semidecision program. -/
theorem leastCandidateProgram_sound (c : PCode) (x a : M)
    (h : Computes (leastCandidateProgram c) x a) : Computes c (pair a x) 0 := by
  obtain ⟨w,hw,_,rfl⟩ := (computes_leastCandidateProgram c x a).mp h
  exact (computes_iff_stage c _ 0).mpr ⟨pi₂ w,hw⟩

/-- Fair search terminates if and only if an accepted candidate exists. -/
theorem leastCandidateProgram_domain (c : PCode) (x : M) :
    (∃ a : M, Computes (leastCandidateProgram c) x a) ↔ ∃ a : M, Computes c (pair a x) 0 := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,leastCandidateProgram_sound c x a ha⟩
  · intro h
    obtain ⟨w,hw⟩ := (leastPair_domain c x).mpr h
    refine ⟨pi₁ w,(computes_leastCandidateProgram c x _).mpr ⟨w,?_,?_,rfl⟩⟩
    · exact (candidateFirstTest_positive c w x).mp ((eval_codeRfindPos_iff _ _ _).mp hw).1
    · intro r hr
      exact (candidateFirstTest_zero c r x).mp (((eval_codeRfindPos_iff _ _ _).mp hw).2 r hr)


end Search

def index (F : Graph) : ℕ := encode (leastCandidateProgram (reorderProgram (semidecisionCode F)))

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The first-order witness matrix in the candidate and certificate coordinates. -/
def certifies (F : Graph) (x a s : M) : Prop :=
  Semiformula.Evalb ![s,(encode (reorderProgram (semidecisionCode F)):M),pair a x,0]
    (evalnCertificateFormula : ArithmeticSemisentence 4)

/-- The finite matrix indexed by a program, input, candidate and stage. -/
def numericalCertificate (c : PCode) (p : (ℕ × ℕ) × ℕ) : Prop :=
  Nat.Partrec.Code.evaln p.2 c (Nat.pair p.1.2 p.1.1) = some 0

theorem numericalCertificate_primrec (c : PCode) : PrimrecPred (numericalCertificate c) := by
  have hinput : Primrec (fun p : (ℕ × ℕ) × ℕ => Nat.pair p.1.2 p.1.1) :=
    Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)
  have harr : Primrec (fun p : (ℕ × ℕ) × ℕ => ((p.2,c),Nat.pair p.1.2 p.1.1)) :=
    (Primrec.snd.pair (Primrec.const c)).pair hinput
  have hcalc : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      Nat.Partrec.Code.evaln p.2 c (Nat.pair p.1.2 p.1.1)) :=
    Nat.Partrec.Code.primrec_evaln.comp harr
  exact Primrec.eq.comp hcalc (Primrec.const (some 0))

theorem certifies_nat (F : Graph) (x a s : ℕ) :
    certifies F x a s ↔ numericalCertificate (reorderProgram (semidecisionCode F)) ((x,a),s) := by
  simpa only [certifies,numericalCertificate,stageComputation,natCast_nat,nat_pair_eq,Option.mem_def] using
    (stageComputation_iff_evaln s (reorderProgram (semidecisionCode F)) (Nat.pair a x) 0)

theorem certifies_primrec (F : Graph) :
    PrimrecPred (fun p : (ℕ × ℕ) × ℕ => certifies F p.1.1 p.1.2 p.2) :=
  (numericalCertificate_primrec (reorderProgram (semidecisionCode F))).of_eq
    (fun p => (certifies_nat F p.1.1 p.1.2 p.2).symm)

theorem exists_certificate (F : Graph) (x a : M) :
    F.val.Evalb ![x,a] ↔ ∃ s : M, certifies F x a s := by
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺₁) inferInstance
  exact (accepts_iff F x a).symm.trans (computes_iff_stage _ _ _)

theorem graph_iff_first_candidate (F : Graph) (x a : M) :
    (eventualGraph (index F)).val.Evalb ![x,a] ↔
      ∃ n : M, certifies F x (pi₁ n) (pi₂ n) ∧
        (∀ m < n, ¬certifies F x (pi₁ m) (pi₂ m)) ∧ a = pi₁ n := by
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺₁) inferInstance
  exact computes_leastCandidateProgram _ x a

theorem search_sound_in_model (F : Graph) (x y : M)
    (h : (eventualGraph (index F)).val.Evalb ![x, y]) : F.val.Evalb ![x, y] := by
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺₁) inferInstance
  have hs : Computes (leastCandidateProgram (reorderProgram (semidecisionCode F))) x y := h
  exact (accepts_iff F x y).mp (leastCandidateProgram_sound _ x y hs)

theorem search_domain_in_model (F : Graph) (x : M) :
    (∃ y : M, (eventualGraph (index F)).val.Evalb ![x, y]) ↔
      ∃ y : M, F.val.Evalb ![x, y] := by
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺₁) inferInstance
  change (∃ y : M, Computes (leastCandidateProgram (reorderProgram (semidecisionCode F))) x y) ↔ _
  rw [leastCandidateProgram_domain]
  exact exists_congr (fun y => accepts_iff F x y)

end Models

theorem search_sound (F : Graph) : 𝗣𝗔 ⊢ soundSentence (index F) F := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, soundSentence_eval]
  exact search_sound_in_model F

theorem search_domain (F : Graph) : 𝗣𝗔 ⊢ domainSentence (index F) F := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, domainSentence_eval]
  exact search_domain_in_model F

/-- Functionality provable in the ambient theory identifies the chosen witness. -/
theorem search_uniform_of_functional (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
    (F : Graph) (hF : T ⊢ functionalSentence F) :
    Uniform T (eventualGraph (index F)) F := by
  apply complete.{0} T
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  have hf : M↓[ℒₒᵣ] ⊧ functionalSentence F :=
    consequence_iff.mp (Theory.Proof.sound hF) M hM
  rw [models_iff, functionalSentence_eval] at hf
  rw [models_iff, uniformSentence_eval]
  intro x y
  constructor
  · exact search_sound_in_model F x y
  · intro hy
    obtain ⟨z, hz⟩ := (search_domain_in_model F x).mpr ⟨y, hy⟩
    have hzy := hf x z y (search_sound_in_model F x z hz) hy
    simpa only [hzy] using hz

/-- Lemma 6.2 with the first-coordinate output. The index and both PA proofs depend only on the graph. -/
theorem functional_search (F : Graph) :
    ∃ e : ℕ, (𝗣𝗔 ⊢ soundSentence e F) ∧ (𝗣𝗔 ⊢ domainSentence e F) ∧
      ∀ (T : ArithmeticTheory) [𝗣𝗔 ⪯ T],
        (T ⊢ functionalSentence F) → Uniform T (eventualGraph e) F :=
  ⟨index F, search_sound F, search_domain F,
    fun T _ hF => search_uniform_of_functional T F hF⟩

end CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch
