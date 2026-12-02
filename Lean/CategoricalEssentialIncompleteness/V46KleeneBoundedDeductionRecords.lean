/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionTracePA
public import CategoricalEssentialIncompleteness.V46CertificateStages

/-! # Bounded records of the first equational deduction

A record contains the original system, its input, the least successful Df13
deduction, a certificate for that deduction and its output. Choosing the least
certificate gives one record for each first deduction. Its final field is the
Df15 output, and the reader returns zero on an invalid record.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord

def prenex : Prenex 𝚺 1 Empty 4 :=
  Classical.choose (exists_prenex_of_hierarchy 𝗣𝗔 firstStage.sigma_prop)

def matrix : 𝚺₀.Semisentence 5 := .mkSigma prenex.sigmaInv.val prenex.sigmaInv.val_deltaZero

def firstWitness : 𝚺₀.Semisentence 5 := .mkSigma
  “w e x h y. !matrix.val w e x h y ∧ ∀ v < w, ¬ !matrix.val v e x h y”

def payload : 𝚺₀.Semisentence 3 := .mkSigma
  “e x t. ∃ b < t+1, ∃ y < t+1, !pairDef.val t b y ∧
     ∃ h < b+1, ∃ w < b+1, !pairDef.val b h w ∧ !firstWitness.val w e x h y”

def computation : 𝚺₀.Semisentence 3 := .mkSigma
  “e x q. ∃ p < q+1, ∃ t < q+1, !pairDef.val q p t ∧ !pairDef.val p e x ∧ !payload.val e x t”

def valid : 𝚺₀.Semisentence 1 := .mkSigma
  “q. ∃ e < q+1, ∃ x < q+1, !computation.val e x q”

def output : 𝚺₀.Semisentence 2 := .mkSigma
  “q y. (!valid.val q ∧ ∃ t < q+1, !pi₂Def.val t q ∧ !pi₂Def.val y t) ∨
     (¬ !valid.val q ∧ y=0)”

def outputGraph : Graph := .mkSigma output.val output.sigma_prop.of_zero

def deductionField : 𝚺₀.Semisentence 2 := .mkSigma
  “h q. ∃ t < q+1, !pi₂Def.val t q ∧ ∃ b < t+1, !pi₁Def.val b t ∧ !pi₁Def.val h b”

abbrev graph := KleeneComputation.graph computation outputGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def deduction (q : M) : M := π₁ (π₁ (π₂ q))
def witness (q : M) : M := π₂ (π₁ (π₂ q))
def value (q : M) : M := π₂ (π₂ q)

theorem matrix_eval (e x h y : M) : firstStage.val.Evalb ![e,x,h,y] ↔
    ∃ w : M, matrix.val.Evalb ![w,e,x,h,y] := by
  have hp : 𝗣𝗔 ⊢ ∀¹* (firstStage.val 🡘 prenex.val) :=
    Classical.choose_spec (exists_prenex_of_hierarchy 𝗣𝗔 firstStage.sigma_prop)
  exact (models_iff_of_provable_iff hp M ![e,x,h,y]).trans (by simp [matrix])

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem firstWitness_eval (w e x h y : M) : firstWitness.val.Evalb ![w,e,x,h,y] ↔
    matrix.val.Evalb ![w,e,x,h,y] ∧ ∀ v < w, ¬matrix.val.Evalb ![v,e,x,h,y] := by
  simp [firstWitness,Matrix.comp_vecCons'']

theorem firstWitness_unique {u v e x h y : M}
    (hu : firstWitness.val.Evalb ![u,e,x,h,y]) (hv : firstWitness.val.Evalb ![v,e,x,h,y]) : u=v := by
  obtain ⟨hu,hum⟩ := (firstWitness_eval _ _ _ _ _).mp hu
  obtain ⟨hv,hvm⟩ := (firstWitness_eval _ _ _ _ _).mp hv
  rcases lt_trichotomy u v with lt | eq | gt
  · exact (hvm _ lt hu).elim
  · exact eq
  · exact (hum _ gt hv).elim

theorem exists_firstWitness (e x h y : M) (hs : firstStage.val.Evalb ![e,x,h,y]) :
    ∃ w : M, firstWitness.val.Evalb ![w,e,x,h,y] := by
  obtain ⟨w,hw⟩ := (matrix_eval e x h y).mp hs
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let B : 𝚺₀.Semiformula M 5 := matrix.rew Rew.emb
  have hd : 𝚺₁-Predicate (fun v : M => matrix.val.Evalb ![v,e,x,h,y]) :=
    ⟨.mkSigma “v. !B.val v &e &x &h &y”, by intro v; simp [B,Matrix.comp_vecCons'']⟩
  obtain ⟨v,hv,hm⟩ := InductionOnHierarchy.least_number 𝚺 1 hd (x := w) hw
  exact ⟨v,(firstWitness_eval _ _ _ _ _).mpr ⟨hv,hm⟩⟩

private theorem payload_eval (e x t : M) : payload.val.Evalb ![e,x,t] ↔
    firstWitness.val.Evalb ![π₂ (π₁ t),e,x,π₁ (π₁ t),π₂ t] := by
  have he : payload.val.Evalb ![e,x,t] ↔ ∃ b ≤ t, ∃ y ≤ t, t=⟪b,y⟫ ∧
      ∃ h ≤ b, ∃ w ≤ b, b=⟪h,w⟫ ∧ firstWitness.val.Evalb ![w,e,x,h,y] := by
    simp [payload, FFL.FirstOrder.Arithmetic.lt_succ_iff_le,Matrix.comp_vecCons'']
  rw [he]
  constructor
  · rintro ⟨b,_,y,_,rfl,h,_,w,_,rfl,hb⟩
    simpa only [pi₁_pair,pi₂_pair] using hb
  · intro hb
    exact ⟨π₁ t,pi₁_le_self t,π₂ t,pi₂_le_self t,(pair_unpair t).symm,
      π₁ (π₁ t),pi₁_le_self _,π₂ (π₁ t),pi₂_le_self _,(pair_unpair _).symm,hb⟩

theorem computation_eval (e x q : M) : computation.val.Evalb ![e,x,q] ↔
    π₁ q=⟪e,x⟫ ∧ firstWitness.val.Evalb ![witness q,e,x,deduction q,value q] := by
  have he : computation.val.Evalb ![e,x,q] ↔
      ∃ p ≤ q, ∃ t ≤ q, q=⟪p,t⟫ ∧ p=⟪e,x⟫ ∧ payload.val.Evalb ![e,x,t] := by
    simp [computation, FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
  rw [he]
  constructor
  · rintro ⟨p,_,t,_,rfl,hp,ht⟩
    simpa only [witness,deduction,value,pi₁_pair,pi₂_pair] using And.intro hp ((payload_eval _ _ _).mp ht)
  · rintro ⟨hp,ht⟩
    exact ⟨π₁ q,pi₁_le_self q,π₂ q,pi₂_le_self q,(pair_unpair q).symm,hp,(payload_eval _ _ _).mpr ht⟩

theorem projection {e x q : M} (hc : computation.val.Evalb ![e,x,q]) :
    firstStage.val.Evalb ![e,x,deduction q,value q] :=
  (matrix_eval _ _ _ _).mpr ⟨witness q,((firstWitness_eval _ _ _ _ _).mp
    ((computation_eval e x q).mp hc).2).1⟩

theorem lift {e x h y : M} (hs : firstStage.val.Evalb ![e,x,h,y]) :
    ∃ q : M, computation.val.Evalb ![e,x,q] ∧ deduction q=h ∧ value q=y := by
  obtain ⟨w,hw⟩ := exists_firstWitness e x h y hs
  refine ⟨⟪⟪e,x⟫,⟪⟪h,w⟫,y⟫⟫, ?_, ?_, ?_⟩
  · exact (computation_eval _ _ _).mpr (by simp [witness,deduction,value,hw])
  · simp [deduction]
  · simp [value]

private theorem record_eq {q e x : M} (hh : π₁ q=⟪e,x⟫) :
    q=⟪⟪e,x⟫,⟪⟪deduction q,witness q⟫,value q⟫⟫ := by
  rw [← hh]
  simp only [deduction,witness,value,pair_unpair]

theorem computation_unique {e x q r : M}
    (hq : computation.val.Evalb ![e,x,q]) (hr : computation.val.Evalb ![e,x,r]) : q=r := by
  obtain ⟨hp,hb⟩ := (firstStage_eval _ _ _ _).mp (projection hq)
  obtain ⟨hp',hb'⟩ := (firstStage_eval _ _ _ _).mp (projection hr)
  have hd : deduction q=deduction r := firstAccepted_unique hp hp'
  have hv : value q=value r := (Arithmetic.output_existsUnique (deduction r)).unique (hd ▸ hb) hb'
  obtain ⟨hq',hw⟩ := (computation_eval _ _ _).mp hq
  obtain ⟨hr',hw'⟩ := (computation_eval _ _ _).mp hr
  rw [hd,hv] at hw
  have he := firstWitness_unique hw hw'
  calc
    q = ⟪⟪e,x⟫,⟪⟪deduction q,witness q⟫,value q⟫⟫ := record_eq hq'
    _ = ⟪⟪e,x⟫,⟪⟪deduction r,witness r⟫,value r⟫⟫ := by rw [hd,hv,he]
    _ = r := (record_eq hr').symm

theorem valid_eval (q : M) : valid.val.Evalb ![q] ↔
    computation.val.Evalb ![π₁ (π₁ q),π₂ (π₁ q),q] := by
  have he : valid.val.Evalb ![q] ↔ ∃ e ≤ q, ∃ x ≤ q, computation.val.Evalb ![e,x,q] := by
    simp [valid, FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
  rw [he]
  constructor
  · rintro ⟨e,_,x,_,h⟩
    have hp := ((computation_eval _ _ _).mp h).1
    simpa only [hp,pi₁_pair,pi₂_pair] using h
  · intro h
    exact ⟨_,le_trans (pi₁_le_self _) (pi₁_le_self q),_,le_trans (pi₂_le_self _) (pi₁_le_self q),h⟩

theorem valid_of_computation {e x q : M} (hc : computation.val.Evalb ![e,x,q]) :
    valid.val.Evalb ![q] := by
  apply (valid_eval q).mpr
  have hh := ((computation_eval _ _ _).mp hc).1
  simpa only [hh,pi₁_pair,pi₂_pair] using hc

def readOutput (q : M) : M := by
  classical
  exact if valid.val.Evalb ![q] then value q else 0

theorem output_eval (q y : M) : outputGraph.val.Evalb ![q,y] ↔ y=readOutput q := by
  classical
  by_cases h : valid.val.Evalb ![q] <;>
    simp [outputGraph,output,readOutput,value,h,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,pi₂_le_self]

theorem read_of_computation {e x q : M} (h : computation.val.Evalb ![e,x,q]) :
    readOutput q=value q := by simp [readOutput,valid_of_computation h]

theorem read_invalid (q : M) (h : ¬valid.val.Evalb ![q]) : readOutput q=0 := by
  simp [readOutput,h]

theorem readOutput_le (q : M) : readOutput q ≤ q := by
  classical
  by_cases h : valid.val.Evalb ![q]
  · simpa [readOutput,value,h] using le_trans (pi₂_le_self (π₂ q)) (pi₂_le_self q)
  · simp [readOutput,h]

theorem deductionField_eval (h q : M) : deductionField.val.Evalb ![h,q] ↔ h=deduction q := by
  simp [deductionField,deduction,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,pi₁_le_self,pi₂_le_self]

theorem trace_eval (e x q y : M) :
    (KleeneComputation.trace computation outputGraph).val.Evalb ![e,x,q,y] ↔
      computation.val.Evalb ![e,x,q] ∧ y=value q := by
  rw [KleeneComputation.trace_eval,KleeneComputation.least_eval,output_eval]
  constructor
  · rintro ⟨⟨hc,_⟩,hy⟩
    exact ⟨hc,hy.trans (read_of_computation hc)⟩
  · rintro ⟨hc,hy⟩
    exact ⟨⟨hc,fun r hr h => hr.ne (computation_unique h hc)⟩,hy.trans (read_of_computation hc).symm⟩

theorem source_trace_iff (e x h y : M) : firstStage.val.Evalb ![e,x,h,y] ↔
    ∃ q : M, (KleeneComputation.trace computation outputGraph).val.Evalb ![e,x,q,y] ∧
      deductionField.val.Evalb ![h,q] := by
  constructor
  · intro hs
    obtain ⟨q,hq,hd,hv⟩ := lift hs
    exact ⟨q,(trace_eval _ _ _ _).mpr ⟨hq,hv.symm⟩,(deductionField_eval _ _).mpr hd.symm⟩
  · rintro ⟨q,ht,hd⟩
    obtain ⟨hq,hv⟩ := (trace_eval _ _ _ _).mp ht
    rw [(deductionField_eval _ _).mp hd,hv]
    exact projection hq

theorem graph_iff (e x y : M) : graph.val.Evalb ![e,x,y] ↔ computationGraph.val.Evalb ![e,x,y] := by
  rw [KleeneComputation.graph_eval,computationGraph_eval]
  constructor
  · rintro ⟨q,ht⟩
    obtain ⟨hq,hv⟩ := (trace_eval _ _ _ _).mp ht
    rw [hv]
    exact ⟨deduction q,(firstStage_eval _ _ _ _).mp (projection hq)⟩
  · rintro ⟨h,hh,hy⟩
    obtain ⟨q,ht,_⟩ := (source_trace_iff e x h y).mp ((firstStage_eval _ _ _ _).mpr ⟨hh,hy⟩)
    exact ⟨q,ht⟩
end Models

def comparisonSentence (S T : 𝚺₁.Semisentence 4) (D : 𝚺₀.Semisentence 2)
    (B G : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “(∀ e x h y, !S.val e x h y ↔ ∃ q, !T.val e x q y ∧ !D.val h q) ∧
     ∀ e x y, !B.val e x y ↔ !G.val e x y”

private theorem comparisonSentence_eval (S T : 𝚺₁.Semisentence 4) (D : 𝚺₀.Semisentence 2)
    (B G : 𝚺₁.Semisentence 3) {M : Type} [ORingStructure M] :
    M↓[ℒₒᵣ] ⊧ comparisonSentence S T D B G ↔
      (∀ e x h y : M, S.val.Evalb ![e,x,h,y] ↔
        ∃ q : M, T.val.Evalb ![e,x,q,y] ∧ D.val.Evalb ![h,q]) ∧
      ∀ e x y : M, B.val.Evalb ![e,x,y] ↔ G.val.Evalb ![e,x,y] := by
  simp [models_iff,comparisonSentence]

theorem comparison_PA : 𝗣𝗔 ⊢ comparisonSentence firstStage (KleeneComputation.trace computation outputGraph)
    deductionField graph computationGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact (comparisonSentence_eval _ _ _ _ _).mpr ⟨source_trace_iff,graph_iff⟩

theorem computation_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ =>
    computation.val.Evalb ![p.1,p.2.1,p.2.2]) := CertificateNumbering.triple_primrec computation

theorem output_primrec : Primrec (readOutput : ℕ → ℕ) := by
  have hb (q : ℕ) : Nat.le (readOutput q) q := by
    rcases FFL.FirstOrder.Arithmetic.le_def.mp (readOutput_le q) with he | ht
    · exact Nat.le_of_eq he
    · exact Nat.le_of_lt ht
  apply Primrec.of_graph ⟨id,Primrec.id,hb⟩
  have h := (delta0_primrec Empty.elim output.sigma_prop).comp
    (Primrec.vector_cons.comp Primrec.fst
      (Primrec.vector_cons.comp Primrec.snd (Primrec.const List.Vector.nil)))
  exact h.of_eq fun p => by
    change _ ↔ readOutput p.1=p.2
    rw [eq_comm,←output_eval]
    simp [List.Vector.cons_get,Semiformula.Evalb,outputGraph]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord
