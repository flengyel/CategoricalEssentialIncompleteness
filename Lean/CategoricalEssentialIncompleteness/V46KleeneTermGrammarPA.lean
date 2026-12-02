/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSystemCoordinatesPA

/-! # Kleene's variables, function letters and terms in PA

Section 56, Df2 through Df4, uses a base letter, arbitrarily many
subscripts, and the term constructors zero, variable, successor, and
application to a finite list of operands. All raw coordinates, including
the arity of an application, range over the model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open Rules

def indexedLetters (S : 𝚺₁.Semisentence 4) (base : ℕ) : 𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “z. ∃ i<z+1, !S.val z i !!base 27”)
  (.mkPi “z. ∃ i<z+1, ∀ w, !S.val w i !!base 27 → z=w”)

def letterDef (base : ℕ) : 𝚫₁.Semisentence 1 := indexedLetters symbolGraph base

def fieldFormula (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 5 :=
  .mkSigma “l p h a z. !L.val l z ∧ !P.val p l z ∧
    !A.val h 0 z ∧ !A.val a 1 z”

def fields : 𝚺₁.Semisentence 5 := fieldFormula lengthGraph prefixGraph componentGraph

def termRules (V F : 𝚫₁.Semisentence 1) (D : 𝚺₁.Semisentence 5) (A : 𝚺₁.Semisentence 3) :
    Fixpoint.Blueprint 0 where
  core := .mkDelta
    (.mkSigma “z C. z=21 ∨ !V.sigma.val z ∨
      ∃ l p h a, !D.val l p h a z ∧ p=z ∧
      ((l=2 ∧ h=23 ∧ a<z ∧ a∈C) ∨ (0<l ∧ !F.sigma.val h ∧
        ∀ i<l, i=0 ∨ ∃ d, !A.val d i z ∧ d<z ∧ d∈C))”)
    (.mkPi “z C. z=21 ∨ !V.pi.val z ∨
      ∀ l p h a, !D.val l p h a z → p=z ∧
      ((l=2 ∧ h=23 ∧ a<z ∧ a∈C) ∨ (0<l ∧ !F.pi.val h ∧
        ∀ i<l, i=0 ∨ ∀ d, !A.val d i z → d<z ∧ d∈C))”)

def termBlueprint : Fixpoint.Blueprint 0 := termRules (letterDef 25) (letterDef 29) fields componentGraph

abbrev termGraph := termBlueprint.fixpointDefΔ₁

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance

def letter (base : ℕ) (z : M) : Prop := ∃ i≤z, z=symbolValue (base:M) 27 i

private theorem indexedLetters_sigma (S : 𝚺₁.Semisentence 4) (b : ℕ) (z : M) :
    (indexedLetters S b).sigma.val.Evalb ![z] ↔ ∃ i≤z, S.val.Evalb ![z,i,(b:M),27] := by
  simp [indexedLetters,numeral_eq_natCast_app,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]

private theorem indexedLetters_pi (S : 𝚺₁.Semisentence 4) (b : ℕ) (z : M) :
    (indexedLetters S b).pi.val.Evalb ![z] ↔ ∃ i≤z, ∀ w : M, S.val.Evalb ![w,i,(b:M),27] → z=w := by
  simp [indexedLetters,numeral_eq_natCast_app,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]

@[simp] theorem letter_sigma (b : ℕ) (z : M) : (letterDef b).sigma.val.Evalb ![z] ↔ letter b z := by
  refine (indexedLetters_sigma symbolGraph b z).trans ?_
  simp only [symbolGraph_eval,letter]

@[simp] theorem letter_pi (b : ℕ) (z : M) : (letterDef b).pi.val.Evalb ![z] ↔ letter b z := by
  refine (indexedLetters_pi symbolGraph b z).trans ?_
  simp [letter]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem fieldFormula_eval (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3) (l p h a z : M) :
    (fieldFormula L P A).val.Evalb ![l,p,h,a,z] ↔ L.val.Evalb ![l,z] ∧ P.val.Evalb ![p,l,z] ∧
      A.val.Evalb ![h,0,z] ∧ A.val.Evalb ![a,1,z] := by simp [fieldFormula]

theorem fields_eval (l p h a z : M) : fields.val.Evalb ![l,p,h,a,z] ↔ l=length z ∧ p=primeProduct z l ∧
    h=coordinate 0 z ∧ a=coordinate 1 z := by
  refine (fieldFormula_eval lengthGraph prefixGraph componentGraph l p h a z).trans ?_
  simp only [lengthGraph_eval,prefixGraph_eval,componentGraph_eval]

def termRule (C : Set M) (z : M) : Prop :=
  z=21 ∨ letter 25 z ∨ (primeProduct z (length z)=z ∧
    ((length z=2 ∧ coordinate 0 z=23 ∧ coordinate 1 z<z ∧ coordinate 1 z∈C) ∨
    (0<length z ∧ letter 29 (coordinate 0 z) ∧
      ∀ i<length z, i=0 ∨ (coordinate i z<z ∧ coordinate i z∈C))))

private theorem ruleSigma_eval (V F : 𝚫₁.Semisentence 1) (D : 𝚺₁.Semisentence 5)
    (A : 𝚺₁.Semisentence 3) (z C : M) :
    (termRules V F D A).core.sigma.val.Evalb ![z,C] ↔ z=21 ∨ V.sigma.val.Evalb ![z] ∨
      ∃ l p h a : M, D.val.Evalb ![l,p,h,a,z] ∧ p=z ∧
        ((l=2 ∧ h=23 ∧ a<z ∧ a∈C) ∨ (0<l ∧ F.sigma.val.Evalb ![h] ∧
          ∀ i<l, i=0 ∨ ∃ d : M, A.val.Evalb ![d,i,z] ∧ d<z ∧ d∈C)) := by
  simp [termRules,Matrix.comp_vecCons'',numeral_eq_natCast_app]

private theorem rulePi_eval (V F : 𝚫₁.Semisentence 1) (D : 𝚺₁.Semisentence 5)
    (A : 𝚺₁.Semisentence 3) (z C : M) :
    (termRules V F D A).core.pi.val.Evalb ![z,C] ↔ z=21 ∨ V.pi.val.Evalb ![z] ∨
      ∀ l p h a : M, D.val.Evalb ![l,p,h,a,z] → p=z ∧
        ((l=2 ∧ h=23 ∧ a<z ∧ a∈C) ∨ (0<l ∧ F.pi.val.Evalb ![h] ∧
          ∀ i<l, i=0 ∨ ∀ d : M, A.val.Evalb ![d,i,z] → d<z ∧ d∈C)) := by
  simp [termRules,Matrix.comp_vecCons'',numeral_eq_natCast_app]

private theorem actualFields (z : M) :
    fields.val.Evalb ![length z,primeProduct z (length z),coordinate 0 z,coordinate 1 z,z] :=
  (fields_eval _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩

private theorem core_sigma (z C : M) : termBlueprint.core.sigma.val.Evalb ![z,C] ↔ termRule {a | a∈C} z := by
  refine (ruleSigma_eval (letterDef 25) (letterDef 29) fields componentGraph z C).trans ?_
  have child (i : M) : (∃ d : M, componentGraph.val.Evalb ![d,i,z] ∧ d<z ∧ d∈C) ↔
      coordinate i z<z ∧ coordinate i z∈C := by simp
  simp only [letter_sigma,child,termRule,Set.mem_ofPred_eq]
  apply or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨l,p,h,a,hf,hr⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (fields_eval l p h a z).mp hf
    exact hr
  · intro hr
    exact ⟨_,_,_,_,actualFields z,hr⟩

private theorem core_pi (z C : M) : termBlueprint.core.pi.val.Evalb ![z,C] ↔ termRule {a | a∈C} z := by
  refine (rulePi_eval (letterDef 25) (letterDef 29) fields componentGraph z C).trans ?_
  have child (i : M) : (∀ d : M, componentGraph.val.Evalb ![d,i,z] → d<z ∧ d∈C) ↔
      coordinate i z<z ∧ coordinate i z∈C := by simp
  simp only [letter_pi,child,termRule,Set.mem_ofPred_eq]
  apply or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · intro h
    exact h _ _ _ _ (actualFields z)
  · intro hr l p h a hf
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (fields_eval l p h a z).mp hf
    exact hr

def termConstruction : Fixpoint.Construction M termBlueprint where
  Φ _ C z := termRule C z
  defined := .mk ⟨by
    intro v
    simpa only [← Matrix.fun_eq_vec_two] using (core_sigma (v 0) (v 1)).trans (core_pi (v 0) (v 1)).symm,
    by
    intro v
    simpa only [← Matrix.fun_eq_vec_two,HierarchySymbol.Semiformula.val_sigma] using core_sigma (v 0) (v 1)⟩
  monotone := by
    rintro C D h _ z (h0 | hv | ⟨he,⟨hl,hh,hs,ha⟩ | ⟨hl,hh,ht⟩⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr ⟨he,Or.inl ⟨hl,hh,hs,h ha⟩⟩)
    · exact Or.inr (Or.inr ⟨he,Or.inr ⟨hl,hh,fun i hi =>
        (ht i hi).imp_right fun ⟨ha,hc⟩ => ⟨ha,h hc⟩⟩⟩)

instance : (termConstruction (M := M)).StrongFinite where
  strong_finite := by
    rintro C _ z (h0 | hv | ⟨he,⟨hl,hh,hs,ha⟩ | ⟨hl,hh,ht⟩⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr ⟨he,Or.inl ⟨hl,hh,hs,ha,hs⟩⟩)
    · exact Or.inr (Or.inr ⟨he,Or.inr ⟨hl,hh,fun i hi =>
        (ht i hi).imp_right fun ⟨ha,hc⟩ => ⟨ha,hc,ha⟩⟩⟩)

def term (z : M) : Prop := termConstruction.Fixpoint ![] z

theorem term_iff (z : M) : term z ↔ termRule {a | term a} z := termConstruction.case
@[simp] theorem term_sigma (z : M) : termGraph.sigma.val.Evalb ![z] ↔ term z :=
  (termConstruction (M := M)).fixpoint_definedΔ₁.iff
@[simp] theorem term_pi (z : M) : termGraph.pi.val.Evalb ![z] ↔ term z :=
  ((termConstruction (M := M)).fixpoint_definedΔ₁.proper.iff' ![z]).trans (term_sigma z)

end Models

theorem letter_nat (b z : ℕ) : letter b z ↔ symbolTest b subscriptSymbol z := by
  have hle (j p : ℕ) : @LE.le ℕ instLE_foundation j p ↔ Nat.le j p := by
    rw [FFL.FirstOrder.Arithmetic.le_def]
    exact ⟨fun h => h.elim Nat.le_of_eq Nat.le_of_lt,Nat.eq_or_lt_of_le⟩
  simp only [letter,hle,symbolValue_nat,natCast_nat,symbolTest,subscriptSymbol]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem entries_mem_iff (z a : ℕ) : a∈entries z ↔ ∃ i<tupleLength z, component i z=a := by
  simp only [entries,List.mem_map,List.mem_range]

theorem entries_tail_iff (z a : ℕ) : a∈(entries z).tail ↔
    ∃ i<tupleLength z, i≠0 ∧ component i z=a := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem h
    have hi : j+1<tupleLength z := by
      simp only [entries,List.length_tail,List.length_map,List.length_range] at hj
      omega
    exact ⟨j+1,hi,Nat.succ_ne_zero _,by simpa only [List.getElem_tail,entries,List.getElem_map,List.getElem_range] using he⟩
  · rintro ⟨_ | j,hj,hn,hc⟩
    · exact (hn rfl).elim
    · have hj' : j<(entries z).tail.length := by
        simp only [entries,List.length_tail,List.length_map,List.length_range]
        omega
      have he : (entries z).tail[j]=a := by simpa only [List.getElem_tail,entries,List.getElem_map,List.getElem_range] using hc
      exact he ▸ List.getElem_mem hj'

theorem term_nat (z : ℕ) : term z ↔ isTerm z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rw [term_iff]
    change termRule {a | term a} z ↔ termStep z (termTable z)
    simp only [termRule,termStep,length_nat,prefix_nat,coordinate_nat,letter_nat,Set.mem_ofPred_eq]
    change (_ ∨ _ ∨ tuple (entries z)=z ∧ _) ↔ _
    apply or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun he => ?_))
    have hpos : 0<z := (KleeneSystemCodes.primeTupleFrom_positive 0 (entries z)).trans_eq he
    have hlt (i : ℕ) : component i z<z := by simpa [coordinate_nat] using coordinate_lt hpos i
    have ht (i : ℕ) : component i z<z ∧ term (component i z) ↔ trueEntry (termTable z) (component i z) :=
      (and_iff_right (hlt i)).trans ((ih _ (hlt i)).trans (trueEntry_iff _ _ (hlt i)).symm)
    apply or_congr (and_congr_right fun _ => and_congr_right fun _ => ht 1)
    apply and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro hf a ha
      obtain ⟨i,hi,hn,rfl⟩ := (entries_tail_iff z a).mp ha
      exact (ht i).mp ((hf i hi).resolve_left hn)
    · intro hf i hi
      by_cases hz : i=0
      · exact Or.inl hz
      · exact Or.inr ((ht i).mpr (hf _ ((entries_tail_iff _ _).mpr ⟨i,hi,hz,rfl⟩)))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
