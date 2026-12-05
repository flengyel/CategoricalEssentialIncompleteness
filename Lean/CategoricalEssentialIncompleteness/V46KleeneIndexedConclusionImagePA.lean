/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneProgramPairParameterPA
public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedProvabilityModels
public import CategoricalEssentialIncompleteness.V46ExponentialProjections

/-! # The image of the equationally indexed family conclusion in Section 8

An input pairs the source parameter with a proof in the original indexed
family. The conclusion must have the translated parameter. The native
conclusion program returns the original source parameter and the sentence
coordinate of that proof.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.IndexedConclusion
open SyntacticPredicates KleeneIndexedTheories.NativeSignedSearch

local notation "A" => ArithmeticIndexedPAEnumeration.axiomCodes
local notation "G" => computationGraph
local notation "H" => UniformTrace.graph
local notation "I" => historyIndexGraph G

def oldIndex := ArithmeticIndexedProvability.printedConclusionIndex A

def conclusionFormula (P : 𝚺₁.Semisentence 3) (T : 𝚺₁.Semisentence 2) (B : 𝚺₁.Semisentence 3)
    (c : ℕ) : Graph :=
  .mkSigma “q w. ∃ e p z, !P.val q e p ∧ !P.val w e z ∧
    ∃ j v, !T.val j e ∧ !P.val v j z ∧ !B.val !!c p v”

def conclusion := conclusionFormula ExponentialPairing.graph I H oldIndex
def conclusionIndex : ℕ := EquationalParameters.program conclusion

def domainFormula (P : 𝚺₁.Semisentence 3) (T : 𝚺₁.Semisentence 2) (B : 𝚺₁.Semisentence 3)
    (c : ℕ) : SyntacticPredicates.Carrier :=
  .mkSigma “q. ∃ e p, !P.val q e p ∧ ∃ j, !T.val j e ∧
    ∃ z v, !P.val v j z ∧ !B.val !!c p v”

def proofDomain := domainFormula ExponentialPairing.graph I H oldIndex

def imageFormula (P B : 𝚺₁.Semisentence 3) (c : ℕ) : 𝚺₁.Semisentence 2 :=
  .mkSigma “e z. ∃ q w, !P.val w e z ∧ !B.val !!c q w”

def provability := imageFormula ExponentialPairing.graph G conclusionIndex

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem conclusionFormula_eval (P : 𝚺₁.Semisentence 3) (T : 𝚺₁.Semisentence 2)
    (B : 𝚺₁.Semisentence 3) (c : ℕ) (hp : ∀ q e p : M, P.val.Evalb ![q,e,p] ↔ q=ExponentialPairing.code e p)
    (ht : ∀ j e : M, T.val.Evalb ![j,e] ↔ j=historyIndex G e) (q w : M) :
    (conclusionFormula P T B c).val.Evalb ![q,w] ↔ ∃ e p z : M,
      q=ExponentialPairing.code e p ∧ w=ExponentialPairing.code e z ∧
      B.val.Evalb ![(c:M),p,ExponentialPairing.code (historyIndex G e) z] := by
  simp [conclusionFormula,hp,ht,numeral_eq_natCast_app]

theorem conclusion_at (e p w : M) : conclusion.val.Evalb ![ExponentialPairing.code e p,w] ↔
    ∃ z : M, w=ExponentialPairing.code e z ∧ (H).val.Evalb ![(oldIndex:M),p,ExponentialPairing.code (historyIndex G e) z] := by
  rw [conclusion,conclusionFormula_eval _ _ _ _ ExponentialPairing.graph_eval (historyIndexGraph_eval G)]
  constructor
  · rintro ⟨a,b,z,he,hw,hc⟩
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective he
    exact ⟨z,hw,hc⟩
  · rintro ⟨z,hw,hc⟩
    exact ⟨e,p,z,rfl,hw,hc⟩

private theorem domainFormula_eval (P : 𝚺₁.Semisentence 3) (T : 𝚺₁.Semisentence 2)
    (B : 𝚺₁.Semisentence 3) (c : ℕ) (hp : ∀ q e p : M, P.val.Evalb ![q,e,p] ↔ q=ExponentialPairing.code e p)
    (ht : ∀ j e : M, T.val.Evalb ![j,e] ↔ j=historyIndex G e) (q : M) :
    (domainFormula P T B c).val.Evalb ![q] ↔ ∃ e p : M, q=ExponentialPairing.code e p ∧
      ∃ z : M, B.val.Evalb ![(c:M),p,ExponentialPairing.code (historyIndex G e) z] := by
  simp [domainFormula,hp,ht,numeral_eq_natCast_app]

theorem domain_at (e p : M) : proofDomain.val.Evalb ![ExponentialPairing.code e p] ↔
    ∃ z : M, (H).val.Evalb ![(oldIndex:M),p,ExponentialPairing.code (historyIndex G e) z] := by
  rw [proofDomain,domainFormula_eval _ _ _ _ ExponentialPairing.graph_eval (historyIndexGraph_eval G)]
  constructor
  · rintro ⟨a,b,he,hc⟩
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective he
    exact hc
  · exact fun hc => ⟨e,p,rfl,hc⟩

end Models

theorem conclusion_functional : 𝗣𝗔 ⊢ functionalSentence conclusion := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro q w v hw hv
  obtain ⟨e,p,rfl⟩ := ExponentialPairing.code_surjective q
  obtain ⟨z,rfl,hz⟩ := (conclusion_at e p w).mp hw
  obtain ⟨y,rfl,hy⟩ := (conclusion_at e p v).mp hv
  have he := UniformTrace.output_unique _ _ _ _ hz hy
  exact congrArg (ExponentialPairing.code e) (ExponentialPairing.code_injective he).2

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem native_at (e p w : M) : (G).val.Evalb ![(conclusionIndex:M),ExponentialPairing.code e p,w] ↔
    ∃ z : M, w=ExponentialPairing.code e z ∧ (H).val.Evalb ![(oldIndex:M),p,ExponentialPairing.code (historyIndex G e) z] :=
  (EquationalParameters.program_eval _ conclusion_functional _ w).trans (conclusion_at e p w)

theorem native_fields (e p z : M) : (G).val.Evalb ![(conclusionIndex:M),ExponentialPairing.code e p,ExponentialPairing.code e z] ↔
    (H).val.Evalb ![(oldIndex:M),p,ExponentialPairing.code (historyIndex G e) z] := by
  rw [native_at]
  constructor
  · rintro ⟨v,hp,hv⟩
    obtain ⟨_,rfl⟩ := ExponentialPairing.code_injective hp
    exact hv
  · exact fun h => ⟨z,rfl,h⟩

theorem native_domain (q : M) : (∃ w : M, (G).val.Evalb ![(conclusionIndex:M),q,w]) ↔ proofDomain.val.Evalb ![q] := by
  obtain ⟨e,p,rfl⟩ := ExponentialPairing.code_surjective q
  rw [domain_at]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨z,_,hz⟩ := (native_at e p w).mp hw
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,(native_fields e p z).mpr hz⟩

theorem conclusion_projections {e p w : M} (h : (G).val.Evalb ![(conclusionIndex:M),ExponentialPairing.code e p,w]) :
    (ArithmeticIndexedProvability.proofCarrier A).val.Evalb ![p] ∧
      ExponentialPairing.firstGraph.val.Evalb ![w,e] ∧
      ∃ z : M, ExponentialPairing.secondGraph.val.Evalb ![w,z] ∧
        NamedArithmeticLiteralTotal.literalPredicate.val.Evalb ![z] ∧
        (H).val.Evalb ![(oldIndex:M),p,ExponentialPairing.code (historyIndex G e) z] := by
  obtain ⟨z,hw,hz⟩ := (native_at e p w).mp h
  have hh := (ArithmeticIndexedProvability.printedProvability_code M A (historyIndex G e) z).mpr ⟨p,hz⟩
  have hs := ArithmeticIndexedProvability.provability_sentence M A _ _
    ((ArithmeticIndexedProvability.printedProvability_eval M A _ _).mp hh)
  have hp := (ArithmeticIndexedProvability.printedConclusionIndex_domain M A p).mp ⟨_,hz⟩
  have hfields := (ExponentialPairing.graph_iff_projections w e z).mp ((ExponentialPairing.graph_eval _ _ _).mpr hw)
  exact ⟨hp,hfields.1,z,hfields.2,hs,hz⟩

theorem provability_code (e z : M) : provability.val.Evalb ![e,z] ↔
    ∃ q : M, (G).val.Evalb ![(conclusionIndex:M),q,ExponentialPairing.code e z] := by
  simp [provability,imageFormula,numeral_eq_natCast_app]

theorem original_image (e z : M) : provability.val.Evalb ![e,z] ↔
    (ArithmeticIndexedProvability.printedProvability A).val.Evalb ![historyIndex G e,z] := by
  rw [provability_code,ArithmeticIndexedProvability.printedProvability_code]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨a,p,rfl⟩ := ExponentialPairing.code_surjective q
    obtain ⟨s,hw,hp⟩ := (native_at a p _).mp hq
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective hw
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨_,(native_fields e p z).mpr hp⟩

theorem provability_comparison (e z : M) : provability.val.Evalb ![e,z] ↔
    (translatedProvability I).val.Evalb ![e,z] := by
  apply (original_image e z).trans
  simp [translatedProvability]

theorem proof_points (e z : M) : provability.val.Evalb ![e,z] ↔
    ∃ p : SyntacticLists.Obj 𝗣𝗔 M (ArithmeticIndexedProvability.proofCarrier A),
      ((SyntacticLists.F 𝗣𝗔 M).map (ArithmeticIndexedProvability.rawConclusion A) p).val=⟪historyIndex G e,z⟫ :=
  (original_image e z).trans ((ArithmeticIndexedProvability.printedProvability_eval M A _ _).trans
    (ArithmeticIndexedProvability.provability_eval M A _ _))

theorem proof_point_at (e z : M) (p : SyntacticLists.Obj 𝗣𝗔 M (ArithmeticIndexedProvability.proofCarrier A)) :
    (G).val.Evalb ![(conclusionIndex:M),ExponentialPairing.code e p.val,ExponentialPairing.code e z] ↔
      ((SyntacticLists.F 𝗣𝗔 M).map (ArithmeticIndexedProvability.printedConclusion A) p).val =
        ExponentialPairing.code (historyIndex G e) z := by
  let w := (SyntacticLists.F 𝗣𝗔 M).map (ArithmeticIndexedProvability.printedConclusion A) p
  have hw : (H).val.Evalb ![(oldIndex:M),p.val,w.val] :=
    (ArithmeticIndexedProvability.printedConclusionIndex_graph M A p.val w.val).mpr
      ((PredicateInterpretation.map_class_eq_iff 𝗣𝗔 M (ArithmeticIndexedProvability.printedRepresentation A) p w).mp rfl)
  apply (native_fields e p.val z).trans
  exact ⟨fun h => UniformTrace.output_unique _ _ _ _ hw h,fun h => h ▸ hw⟩

theorem provability_sentence {e z : M} (h : provability.val.Evalb ![e,z]) :
    NamedArithmeticLiteralTotal.literalPredicate.val.Evalb ![z] :=
  ArithmeticIndexedProvability.provability_sentence M A _ _
    ((ArithmeticIndexedProvability.printedProvability_eval M A _ _).mp ((original_image e z).mp h))

end Models

def conclusionLaws (P B : 𝚺₁.Semisentence 3) (D : SyntacticPredicates.Carrier)
    (Pr Q : 𝚺₁.Semisentence 2) (c : ℕ) : ArithmeticSentence :=
  “(∀ q, (∃ w, !B.val !!c q w) ↔ !D.val q) ∧
    (∀ e z, !Pr.val e z ↔ ∃ q w, !P.val w e z ∧ !B.val !!c q w) ∧
    (∀ e z, !Pr.val e z ↔ !Q.val e z) ∧ ∀ e z, !Pr.val e z → !NamedArithmeticLiteralTotal.literalPredicate.val z”

theorem conclusion_PA : 𝗣𝗔 ⊢ conclusionLaws ExponentialPairing.graph G proofDomain provability
    (translatedProvability I) conclusionIndex := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hs (e z : M) (h : provability.val.Evalb ![e,z]) := provability_sentence h
  simpa [models_iff,conclusionLaws,numeral_eq_natCast_app] using
    And.intro (native_domain (M:=M)) (And.intro (provability_code (M:=M)) (And.intro (provability_comparison (M:=M)) hs))

def projectionLaws (P B K : 𝚺₁.Semisentence 3) (T F S : 𝚺₁.Semisentence 2)
    (D Z : SyntacticPredicates.Carrier) (c k : ℕ) : ArithmeticSentence :=
  “∀ e p q w, !P.val q e p → !B.val !!c q w → !D.val p ∧ !F.val w e ∧
    ∃ z, !S.val w z ∧ !Z.val z ∧ ∃ j v, !T.val j e ∧ !P.val v j z ∧ !K.val !!k p v”

theorem projections_PA : 𝗣𝗔 ⊢ projectionLaws ExponentialPairing.graph G H I ExponentialPairing.firstGraph
    ExponentialPairing.secondGraph (ArithmeticIndexedProvability.proofCarrier A)
    NamedArithmeticLiteralTotal.literalPredicate conclusionIndex oldIndex := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h (e p q w : M) (hq : q=ExponentialPairing.code e p) (hw : (G).val.Evalb ![(conclusionIndex:M),q,w]) :
      (ArithmeticIndexedProvability.proofCarrier A).val.Evalb ![p] ∧ ExponentialPairing.firstGraph.val.Evalb ![w,e] ∧
      ∃ z : M, ExponentialPairing.secondGraph.val.Evalb ![w,z] ∧ NamedArithmeticLiteralTotal.literalPredicate.val.Evalb ![z] ∧
        (H).val.Evalb ![(oldIndex:M),p,ExponentialPairing.code (historyIndex G e) z] := by
    subst q
    exact conclusion_projections hw
  simpa [models_iff,projectionLaws,numeral_eq_natCast_app] using h

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.IndexedConclusion
