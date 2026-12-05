/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionFixedPointPA

/-! # The principal equation and the least accepted deduction

Kleene's Df13 (§56, p. 278) reads the principal function from the last
equation of the given system. For one argument it requires a conclusion
of the form `f(numeral x) = numeral y`. Section 57 selects the least code
of any such deduction. Df15 reads its output from the original code by
taking the exponent of two, then the exponent of five, then the inverse
numeral function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def principalFunctionFormula (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 2 :=
  .mkSigma “p z. ∃ u, !L.val u z ∧ ∃ l, !A.val l 1 u ∧ !A.val p 0 l”

def principalFunctionGraph : 𝚺₁.Semisentence 2 := principalFunctionFormula lastGraph componentGraph

def principalConclusionFormula (P : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3)
    (E : 𝚺₁.Semisentence 4) (F N : 𝚫₁.Semisentence 1) : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “z x w. ∃ p, !P.val p z ∧ ∃ c, !A.val c 0 w ∧ ∃ r, !A.val r 2 c ∧
    !F.sigma.val p ∧ !E.val c p x r ∧ !N.sigma.val r”)
  (.mkPi “z x w. ∀ p, !P.val p z → ∀ c, !A.val c 0 w → ∀ r, !A.val r 2 c →
    ∀ k, !E.val k p x r → !F.pi.val p ∧ c=k ∧ !N.pi.val r”)

def principalConclusionTest : 𝚫₁.Semisentence 3 :=
  principalConclusionFormula principalFunctionGraph componentGraph Rules.conclusionShape (letterDef 29) numeralCodeTest

def acceptedFormula (D : 𝚫₁.Semisentence 2) (C : 𝚫₁.Semisentence 3) : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “z x w. !D.sigma.val w z ∧ !C.sigma.val z x w”)
  (.mkPi “z x w. !D.pi.val w z ∧ !C.pi.val z x w”)

def acceptedTest : 𝚫₁.Semisentence 3 := acceptedFormula deductionTest principalConclusionTest

def firstAcceptedFormula (H : 𝚫₁.Semisentence 3) : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “z x w. !H.sigma.val z x w ∧ ∀ t<w, ¬!H.pi.val z x t”)
  (.mkPi “z x w. !H.pi.val z x w ∧ ∀ t<w, ¬!H.sigma.val z x t”)

def firstAcceptedTest : 𝚫₁.Semisentence 3 := firstAcceptedFormula acceptedTest

def computationFormula (H : 𝚫₁.Semisentence 3) (O : 𝚺₁.Semisentence 2) : 𝚺₁.Semisentence 3 :=
  .mkSigma “z x y. ∃ w, !H.sigma.val z x w ∧ !O.val w y”

def computationGraph : 𝚺₁.Semisentence 3 := computationFormula firstAcceptedTest rawOutputGraph

private def primeNumerals (P : 𝚺₁.Semisentence 2) (p i : ℕ) : 𝚺₁.Sentence := .mkSigma “!P.val !!p !!i”

private theorem primeNumerals_eval (P : 𝚺₁.Semisentence 2) (p i : ℕ) {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    M↓[ℒₒᵣ] ⊧ (primeNumerals P p i).val ↔ P.val.Evalb ![(p:M),(i:M)] := by
  simp [models_iff,primeNumerals,numeral_eq_natCast_app]

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance computationISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem primeAt_numeral (i : ℕ) : primeAt (i:M)=(Nat.nth Nat.Prime i:M) := by
  let p := Nat.nth Nat.Prime i
  have h : ℕ↓[ℒₒᵣ] ⊧ (primeNumerals primeGraph p i).val := by
    apply (primeNumerals_eval primeGraph p i).mpr
    simpa only [natCast_nat] using (primeGraph_eval p i).mpr (primeAt_nat i).symm
  have hp : 𝗣𝗔 ⊢ (primeNumerals primeGraph p i).val :=
    sigma_one_completeness (primeNumerals primeGraph p i).sigma_prop h
  have hm : M↓[ℒₒᵣ] ⊧ (primeNumerals primeGraph p i).val := models_of_provable inferInstance hp
  exact ((primeGraph_eval _ _).mp ((primeNumerals_eval primeGraph p i).mp hm)).symm

theorem coordinate_two_eq_right (w : M) : coordinate 2 w=Rules.right w := by
  have hp : primeAt (2:M)=5 := by simpa using (primeAt_numeral (M := M) 2)
  apply (Rules.right_iff _ _).mp
  simpa only [hp] using coordinate_spec (2:M) w

def principalFunction (z : M) : M := coordinate 0 (coordinate 1 (finalEquation z))

private theorem principalFunctionFormula_eval (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3)
    (hl : ∀ c z : M, L.val.Evalb ![c,z] ↔ c=finalEquation z)
    (ha : ∀ a i z : M, A.val.Evalb ![a,i,z] ↔ a=coordinate i z) (p z : M) :
    (principalFunctionFormula L A).val.Evalb ![p,z] ↔ p=principalFunction z := by
  simp [principalFunctionFormula,principalFunction,hl,ha]

@[simp] theorem principalFunctionGraph_eval (p z : M) :
    principalFunctionGraph.val.Evalb ![p,z] ↔ p=principalFunction z :=
  principalFunctionFormula_eval lastGraph componentGraph lastGraph_eval componentGraph_eval p z

def principalConclusion (z x w : M) : Prop :=
  letter 29 (principalFunction z) ∧
    coordinate 0 w=Rules.expectedEquation (principalFunction z) x (coordinate 2 (coordinate 0 w)) ∧
    numeralCode (coordinate 2 (coordinate 0 w))

private theorem principalConclusionFormula_sigma (P : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3)
    (E : 𝚺₁.Semisentence 4) (F N : 𝚫₁.Semisentence 1)
    (hp : ∀ p z : M, P.val.Evalb ![p,z] ↔ p=principalFunction z)
    (ha : ∀ a i z : M, A.val.Evalb ![a,i,z] ↔ a=coordinate i z)
    (he : ∀ c p x r : M, E.val.Evalb ![c,p,x,r] ↔ c=Rules.expectedEquation p x r)
    (hf : ∀ p : M, F.sigma.val.Evalb ![p] ↔ letter 29 p)
    (hn : ∀ r : M, N.sigma.val.Evalb ![r] ↔ numeralCode r) (z x w : M) :
    (principalConclusionFormula P A E F N).sigma.val.Evalb ![z,x,w] ↔ principalConclusion z x w := by
  simp [principalConclusionFormula,principalConclusion,hp,ha,he,hf,hn]

private theorem principalConclusionFormula_pi (P : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3)
    (E : 𝚺₁.Semisentence 4) (F N : 𝚫₁.Semisentence 1)
    (hp : ∀ p z : M, P.val.Evalb ![p,z] ↔ p=principalFunction z)
    (ha : ∀ a i z : M, A.val.Evalb ![a,i,z] ↔ a=coordinate i z)
    (he : ∀ c p x r : M, E.val.Evalb ![c,p,x,r] ↔ c=Rules.expectedEquation p x r)
    (hf : ∀ p : M, F.pi.val.Evalb ![p] ↔ letter 29 p)
    (hn : ∀ r : M, N.pi.val.Evalb ![r] ↔ numeralCode r) (z x w : M) :
    (principalConclusionFormula P A E F N).pi.val.Evalb ![z,x,w] ↔ principalConclusion z x w := by
  simp [principalConclusionFormula,principalConclusion,hp,ha,he,hf,hn]

@[simp] theorem principalConclusion_sigma (z x w : M) :
    principalConclusionTest.sigma.val.Evalb ![z,x,w] ↔ principalConclusion z x w :=
  principalConclusionFormula_sigma principalFunctionGraph componentGraph Rules.conclusionShape (letterDef 29) numeralCodeTest
    principalFunctionGraph_eval componentGraph_eval Rules.conclusionShape_eval (letter_sigma 29) numeralCode_sigma z x w

@[simp] theorem principalConclusion_pi (z x w : M) :
    principalConclusionTest.pi.val.Evalb ![z,x,w] ↔ principalConclusion z x w :=
  principalConclusionFormula_pi principalFunctionGraph componentGraph Rules.conclusionShape (letterDef 29) numeralCodeTest
    principalFunctionGraph_eval componentGraph_eval Rules.conclusionShape_eval (letter_pi 29) numeralCode_pi z x w

theorem principalConclusion_output {z x w : M} (h : principalConclusion z x w) (y : M) :
    rawOutputGraph.val.Evalb ![w,y] ↔ coordinate 2 (coordinate 0 w)=numeralValue y := by
  have hread : rawOutputGraph.val.Evalb ![w,y] ↔ inverseGraph.val.Evalb ![y,coordinate 2 (coordinate 0 w)] := by
    simp [rawOutputGraph,coordinate_two_eq_right,coordinate_zero_eq_root,numeral_eq_natCast_app]
  obtain ⟨n,_,hn⟩ := h.2.2
  rw [hread,hn,inverse_numeral]
  exact ⟨fun he => congrArg numeralValue he.symm,fun he => numeral_strictMono.injective he.symm⟩

def accepted (z x w : M) : Prop := derives z w ∧ principalConclusion z x w

def firstAccepted (z x w : M) : Prop := accepted z x w ∧ ∀ t<w, ¬accepted z x t

private theorem acceptedFormula_sigma (D : 𝚫₁.Semisentence 2) (C : 𝚫₁.Semisentence 3)
    (hd : ∀ w z : M, D.sigma.val.Evalb ![w,z] ↔ derives z w)
    (hc : ∀ z x w : M, C.sigma.val.Evalb ![z,x,w] ↔ principalConclusion z x w) (z x w : M) :
    (acceptedFormula D C).sigma.val.Evalb ![z,x,w] ↔ accepted z x w := by simp [acceptedFormula,accepted,hd,hc]

private theorem acceptedFormula_pi (D : 𝚫₁.Semisentence 2) (C : 𝚫₁.Semisentence 3)
    (hd : ∀ w z : M, D.pi.val.Evalb ![w,z] ↔ derives z w)
    (hc : ∀ z x w : M, C.pi.val.Evalb ![z,x,w] ↔ principalConclusion z x w) (z x w : M) :
    (acceptedFormula D C).pi.val.Evalb ![z,x,w] ↔ accepted z x w := by simp [acceptedFormula,accepted,hd,hc]

@[simp] theorem accepted_sigma (z x w : M) : acceptedTest.sigma.val.Evalb ![z,x,w] ↔ accepted z x w :=
  acceptedFormula_sigma deductionTest principalConclusionTest deduction_sigma principalConclusion_sigma z x w

@[simp] theorem accepted_pi (z x w : M) : acceptedTest.pi.val.Evalb ![z,x,w] ↔ accepted z x w :=
  acceptedFormula_pi deductionTest principalConclusionTest deduction_pi principalConclusion_pi z x w

private theorem firstAcceptedFormula_eval (H : 𝚫₁.Semisentence 3)
    (hs : ∀ z x w : M, H.sigma.val.Evalb ![z,x,w] ↔ accepted z x w)
    (hp : ∀ z x w : M, H.pi.val.Evalb ![z,x,w] ↔ accepted z x w) (z x w : M) :
    ((firstAcceptedFormula H).sigma.val.Evalb ![z,x,w] ↔ firstAccepted z x w) ∧
      ((firstAcceptedFormula H).pi.val.Evalb ![z,x,w] ↔ firstAccepted z x w) := by
  simp [firstAcceptedFormula,firstAccepted,hs,hp]

@[simp] theorem firstAccepted_sigma (z x w : M) : firstAcceptedTest.sigma.val.Evalb ![z,x,w] ↔ firstAccepted z x w :=
  (firstAcceptedFormula_eval acceptedTest accepted_sigma accepted_pi z x w).1

@[simp] theorem firstAccepted_pi (z x w : M) : firstAcceptedTest.pi.val.Evalb ![z,x,w] ↔ firstAccepted z x w :=
  (firstAcceptedFormula_eval acceptedTest accepted_sigma accepted_pi z x w).2

theorem firstAccepted_exists {z x w : M} (h : accepted z x w) : ∃ q, firstAccepted z x q := by
  let A : 𝚺₁.Semiformula M 3 := acceptedTest.sigma.rew Rew.emb
  have hd : 𝚺₁-Predicate (fun q : M => accepted z x q) :=
    ⟨.mkSigma “q. !A.val &z &x q”,by intro v; simp [A]⟩
  obtain ⟨q,hq,hmin⟩ := InductionOnHierarchy.least_number 𝚺 1 hd (x := w) h
  exact ⟨q,hq,hmin⟩

theorem firstAccepted_unique {z x p q : M} (hp : firstAccepted z x p) (hq : firstAccepted z x q) : p=q := by
  rcases lt_trichotomy p q with h | h | h
  · exact (hq.2 p h hp.1).elim
  · exact h
  · exact (hp.2 q h hq.1).elim

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem computationFormula_eval (H : 𝚫₁.Semisentence 3) (O : 𝚺₁.Semisentence 2)
    (z x y : M) : (computationFormula H O).val.Evalb ![z,x,y] ↔
    ∃ w : M, H.sigma.val.Evalb ![z,x,w] ∧ O.val.Evalb ![w,y] := by simp [computationFormula]

theorem computationGraph_eval (z x y : M) : computationGraph.val.Evalb ![z,x,y] ↔
    ∃ w : M, firstAccepted z x w ∧ rawOutputGraph.val.Evalb ![w,y] := by
  simpa only [computationGraph,firstAccepted_sigma] using computationFormula_eval firstAcceptedTest rawOutputGraph z x y

theorem computation_functional {z x y v : M} (hy : computationGraph.val.Evalb ![z,x,y])
    (hv : computationGraph.val.Evalb ![z,x,v]) : y=v := by
  obtain ⟨p,hp,hy⟩ := (computationGraph_eval z x y).mp hy
  obtain ⟨q,hq,hv⟩ := (computationGraph_eval z x v).mp hv
  obtain rfl := firstAccepted_unique hp hq
  exact (output_existsUnique p).unique hy hv

theorem computation_domain (z x : M) : (∃ y : M, computationGraph.val.Evalb ![z,x,y]) ↔ ∃ w, accepted z x w := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,hw,_⟩ := (computationGraph_eval z x y).mp hy
    exact ⟨w,hw.1⟩
  · rintro ⟨w,hw⟩
    obtain ⟨q,hq⟩ := firstAccepted_exists hw
    obtain ⟨y,hy⟩ := (output_existsUnique q).exists
    exact ⟨y,(computationGraph_eval z x y).mpr ⟨q,hq,hy⟩⟩

end Models

theorem principalFunction_nat (z : ℕ) : principalFunction z=principal z := by
  simp only [principalFunction,coordinate_nat,finalEquation_nat,Rules.lastEquation,principal]

theorem principalConclusion_nat (z x w : ℕ) : principalConclusion z x w ↔ outputConclusion z x w := by
  simp only [principalConclusion,principalFunction_nat,letter_nat,coordinate_nat,
    Rules.expectedEquation_nat,numeralCode_nat,outputConclusion,functionSymbol]

theorem accepted_nat (z x w : ℕ) : accepted z x w ↔ successfulDeduction z x w := by
  simp only [accepted,derives_nat,principalConclusion_nat,successfulDeduction]

theorem firstAccepted_nat (z x w : ℕ) : firstAccepted z x w ↔ leastDeduction z x w := by
  simp only [firstAccepted,accepted_nat,leastDeduction]

theorem computationGraph_nat (z x y : ℕ) : computationGraph.val.Evalb ![z,x,y] ↔ evaluation z x y := by
  simp only [computationGraph_eval,firstAccepted_nat,output_nat,evaluation,eq_comm]

def computationSentence (H G : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “∀ z x, ((∃ y, !G.val z x y) ↔ (∃ w, !H.val z x w)) ∧
    ∀ y v, !G.val z x y → !G.val z x v → y=v”

def computationLaws : ArithmeticSentence := computationSentence acceptedTest.sigma computationGraph

private theorem computationSentence_eval (H G : 𝚺₁.Semisentence 3) {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hh : ∀ z x w : M, H.val.Evalb ![z,x,w] ↔ accepted z x w)
    (hg : ∀ z x y : M, G.val.Evalb ![z,x,y] ↔ computationGraph.val.Evalb ![z,x,y]) :
    M↓[ℒₒᵣ] ⊧ computationSentence H G := by
  simp [models_iff,computationSentence,hh,hg,computation_domain]
  exact fun _ _ _ _ => computation_functional

theorem computation_PA : 𝗣𝗔 ⊢ computationLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact computationSentence_eval acceptedTest.sigma computationGraph (accepted_sigma (M := M)) (fun _ _ _ => Iff.rfl)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
