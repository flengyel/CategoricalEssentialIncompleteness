/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SignedSupportTests
public import CategoricalEssentialIncompleteness.V46ParameterizedProofInduction

/-! # The signed support invariant of Proposition 4.9

In the slice over the list of atom indices, the support test implies the truth value
of the conclusion. The two tests use the positive and negative lists collected
from the original derivation algebra.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SignedSupportSoundness
open FiniteSupportConsistency SignedSupportTests
open DerivationFiniteSupport (ruleConstructor)
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V X W : D} (F : NullaryPresentations V) (a b : Subobject X)
  (L : StableListAlgebra X) (E : DecidableVariables X)
  (La : StableListAlgebra (a : D)) (Lb : StableListAlgebra (b : D))
local notation "S" => F.syntaxData X
local notation "R" => CategoricalSyntax.logicalRules (F.syntaxData X) (Subobject.arrow (SignedFirstOrder.axioms F a b))
local notation "P" => F.proofs X (SignedFirstOrder.axioms F a b)
local notation "Ls" => L.algebra.carrier
local notation "v" => ParameterizedBooleanValuation.evaluate (S) L.algebra.carrier (atomAssignment L E)

private theorem implies_eq {W : D} (p q : W ⟶ Two D) :
    Two.binary NullaryBooleanValuation.implies p q = p ⇨ q := by
  rw [_root_.himp_eq]
  exact Two.check₂ (fun _ a b => Two.binary NullaryBooleanValuation.implies a b)
    (fun _ a b => b ⊔ aᶜ) (by intros; simp) (by intros; simp)
    (by intro W a b; cases a <;> cases b <;> simp [NullaryBooleanValuation.implies]) W p q

def supportTest (k : W ⟶ Ls) (p : W ⟶ La.algebra.carrier) (n : W ⟶ Lb.algebra.carrier) :=
  positive L E La a.arrow k p ⊓ negative L E Lb b.arrow k n

/-- The implication whose true fiber is the subalgebra in Appendix A.7. -/
def invariant (k : W ⟶ Ls) (d : W ⟶ (P).a.left) : W ⟶ Two D :=
  Two.binary NullaryBooleanValuation.implies
    (supportTest a b L E La Lb k (d ≫ positiveLabels F a b La) (d ≫ negativeLabels F a b Lb))
    ((v) k (d ≫ (P).a.hom))

theorem invariant_iff (k : W ⟶ Ls) (d : W ⟶ (P).a.left) :
    invariant F a b L E La Lb k d = ⊤ ↔
      supportTest a b L E La Lb k (d ≫ positiveLabels F a b La) (d ≫ negativeLabels F a b Lb) ≤
        (v) k (d ≫ (P).a.hom) := by
  rw [invariant, implies_eq, himp_eq_top_iff]

theorem invariant_comp {Y : D} (i : Y ⟶ W) (k : W ⟶ Ls) (d : W ⟶ (P).a.left) :
    i ≫ invariant F a b L E La Lb k d = invariant F a b L E La Lb (i ≫ k) (i ≫ d) := by
  simp only [invariant, supportTest, Two.comp_binary, Two.inf_def, comp_positive, comp_negative,
    ParameterizedBooleanValuation.evaluate_precomp, Category.assoc]

private theorem positive_conclusion :
    (coprod.inl ≫ (signedAxiomIso F a b).inv ≫ coprod.inr ≫ (R).nullaryToProof P) ≫ (P).a.hom =
      a.arrow ≫ NullaryInterpretation.atomFormula (S) := by
  have h : (signedAxiomIso F a b).inv ≫ (SignedFirstOrder.axioms F a b).arrow = signedCopair F a b := by
    simp [signedAxiomIso, Subobject.isoOfMkEqMk_inv, signedCopair]
  simp only [Category.assoc, RulePresentation.nullaryToProof_conclusion]
  change coprod.inl ≫ _ ≫ coprod.inr ≫ coprod.desc _ _ = _
  rw [coprod.inr_desc, ← Category.assoc (signedAxiomIso F a b).inv, h]
  simp only [signedCopair, coprod.inl_desc_assoc, Category.assoc, NullaryInterpretation.atomSentence_inclusion]

private theorem negative_conclusion :
    (coprod.inr ≫ (signedAxiomIso F a b).inv ≫ coprod.inr ≫ (R).nullaryToProof P) ≫ (P).a.hom =
      b.arrow ≫ NullaryInterpretation.atomFormula (S) ≫ (S).negationConstructor := by
  have h : (signedAxiomIso F a b).inv ≫ (SignedFirstOrder.axioms F a b).arrow = signedCopair F a b := by
    simp [signedAxiomIso, Subobject.isoOfMkEqMk_inv, signedCopair]
  simp only [Category.assoc, RulePresentation.nullaryToProof_conclusion]
  change coprod.inr ≫ _ ≫ coprod.inr ≫ coprod.desc _ _ = _
  rw [coprod.inr_desc, ← Category.assoc (signedAxiomIso F a b).inv, h]
  simp only [signedCopair, coprod.inr_desc_assoc, Category.assoc, CategoricalSyntax.sentenceNegation_inclusion,
    NullaryInterpretation.atomSentence_inclusion_assoc]

theorem positive_axiom (k : W ⟶ Ls) (u : W ⟶ (a : D)) :
    invariant F a b L E La Lb k
      (u ≫ (coprod.inl ≫ (signedAxiomIso F a b).inv ≫ coprod.inr ≫ (R).nullaryToProof P)) = ⊤ := by
  apply (invariant_iff F a b L E La Lb _ _).mpr
  erw [Category.assoc u _ (P).a.hom, positive_conclusion F a b, ← Category.assoc u a.arrow, atom_value]
  simp only [supportTest, positiveLabels, negativeLabels, Category.assoc u,
    positive_leaf_support, positive_singleton, terminal.comp_from_assoc, negative_nil, inf_top_eq,
    le_refl]

theorem negative_axiom (k : W ⟶ Ls) (u : W ⟶ (b : D)) :
    invariant F a b L E La Lb k
      (u ≫ (coprod.inr ≫ (signedAxiomIso F a b).inv ≫ coprod.inr ≫ (R).nullaryToProof P)) = ⊤ := by
  apply (invariant_iff F a b L E La Lb _ _).mpr
  erw [Category.assoc u _ (P).a.hom, negative_conclusion F a b, ← Category.assoc u b.arrow,
    ← Category.assoc (u ≫ b.arrow), ParameterizedBooleanValuation.evaluate_negation, atom_value]
  simp only [supportTest, positiveLabels, negativeLabels, Category.assoc u, negative_leaf_support,
    negative_singleton, terminal.comp_from_assoc, positive_nil, top_inf_eq, Two.compl_def, le_refl]

theorem logical_axiom (k : W ⟶ Ls) (u : W ⟶ (S).logicalParameters) :
    invariant F a b L E La Lb k (u ≫ coprod.inl ≫ (R).nullaryToProof P) = ⊤ := by
  apply (invariant_iff F a b L E La Lb _ _).mpr
  have eqn : (u ≫ coprod.inl ≫ (R).nullaryToProof P) ≫ (P).a.hom = u ≫ (S).logicalAxioms := by
    rw [Category.assoc, Category.assoc, RulePresentation.nullaryToProof_conclusion]
    change u ≫ coprod.inl ≫ coprod.desc _ _ = _
    rw [coprod.inl_desc]
  rw [eqn, logical_axioms_value]
  exact le_top

private theorem coproduct_true {A B K : D}
    (t : ∀ {Y : D}, (Y ⟶ K) → (Y ⟶ A ⨿ B) → (Y ⟶ Two D))
    (pre : ∀ {Y Z : D} (i : Z ⟶ Y) (k : Y ⟶ K) (d : Y ⟶ A ⨿ B),
      i ≫ t k d = t (i ≫ k) (i ≫ d))
    (ha : ∀ {Y : D} (k : Y ⟶ K) (x : Y ⟶ A), t k (x ≫ coprod.inl) = ⊤)
    (hb : ∀ {Y : D} (k : Y ⟶ K) (x : Y ⟶ B), t k (x ≫ coprod.inr) = ⊤)
    (k : W ⟶ K) (d : W ⟶ A ⨿ B) : t k d = ⊤ := by
  apply BinaryCofan.IsColimit.hom_ext (SumFibers.isColimit d)
  · change pullback.fst d coprod.inl ≫ t k d = _
    rw [pre, pullback.condition, ha]
    exact (Two.comp_constant _ true).symm
  · change pullback.fst d coprod.inr ≫ t k d = _
    rw [pre, pullback.condition, hb]
    exact (Two.comp_constant _ true).symm

theorem nullary (k : W ⟶ Ls) (r : W ⟶ (R).instances 0) :
    invariant F a b L E La Lb k (r ≫ (R).nullaryToProof P) = ⊤ := by
  apply coproduct_true
      (fun {_} k r => invariant F a b L E La Lb k (r ≫ (R).nullaryToProof P))
      (fun i k x => by rw [invariant_comp, Category.assoc])
      (fun k x => by simpa only [Category.assoc] using logical_axiom F a b L E La Lb k x) _ k r
  intro Y l ax
  let u := ax ≫ (signedAxiomIso F a b).hom
  have h := coproduct_true
    (fun {_} k r => invariant F a b L E La Lb k (r ≫ (signedAxiomIso F a b).inv ≫ coprod.inr ≫
      (R).nullaryToProof P))
    (fun i k x => by rw [invariant_comp, Category.assoc])
    (fun k x => by simpa only [Category.assoc] using positive_axiom F a b L E La Lb k x)
    (fun k x => by simpa only [Category.assoc] using negative_axiom F a b L E La Lb k x) l u
  simpa only [u, Category.assoc, Iso.hom_inv_id_assoc] using h

private theorem conclusion (i : Fin 3) :
    ruleConstructor R P i ≫ (P).a.hom = (R).ruleConclusion (P).a i := by
  change (Sigma.ι _ i ≫ (P).str.left) ≫ (P).a.hom = _
  rw [Category.assoc, Over.w (P).str]
  exact Sigma.ι_comp_desc _ _

theorem generalization (k : W ⟶ Ls) (r : W ⟶ (R).ruleObject (P).a 1)
    (ih : invariant F a b L E La Lb k (r ≫ pullback.snd _ _) = ⊤) :
    invariant F a b L E La Lb k (r ≫ ruleConstructor R P 1) = ⊤ := by
  apply (invariant_iff F a b L E La Lb _ _).mpr
  have hp := (invariant_iff F a b L E La Lb _ _).mp ih
  have h : (r ≫ pullback.fst ((R).premises 1) (finitePowerMap (P).a.hom 1)) ≫ prod.snd =
      (r ≫ pullback.snd _ _) ≫ (P).a.hom := by
    exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)
  simp only [positiveLabels, negativeLabels, signedSupport, Category.assoc, conclusion,
    DerivationFiniteSupport.unary_collect] at hp ⊢
  change _ ≤ (v) k (r ≫ pullback.fst _ _ ≫ (S).quantifierConstructor)
  erw [← Category.assoc r (pullback.fst _ _) (S).quantifierConstructor,
    ParameterizedBooleanValuation.evaluate_quantifier_input, h]
  simp only [Category.assoc] at hp ⊢
  exact hp

private theorem nullary_rule (k : W ⟶ Ls) (r : W ⟶ (R).ruleObject (P).a 0) :
    invariant F a b L E La Lb k (r ≫ ruleConstructor R P 0) = ⊤ := by
  let j := pullback.fst ((R).premises 0) (finitePowerMap (P).a.hom 0)
  have hj : j ≫ (R).nullaryRule (P).a = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [j, Category.assoc, Category.id_comp]
      erw [RulePresentation.nullaryRule_fst, Category.comp_id]
      rfl
    · exact terminal.hom_ext _ _
  have eqn : (r ≫ j) ≫ (R).nullaryToProof P = r ≫ ruleConstructor R P 0 := by
    change (r ≫ j) ≫ (R).nullaryRule (P).a ≫ ruleConstructor R P 0 = _
    rw [Category.assoc, ← Category.assoc j, hj, Category.id_comp]
  rw [← eqn]
  exact nullary F a b L E La Lb k _

/-- The conjunction of the two signed tests sends componentwise concatenation to meet. -/
theorem supportTest_append (k : W ⟶ Ls) (p p' : W ⟶ La.algebra.carrier)
    (n n' : W ⟶ Lb.algebra.carrier) :
    supportTest a b L E La Lb k (prod.lift p p' ≫ La.append) (prod.lift n n' ≫ Lb.append) =
      supportTest a b L E La Lb k p n ⊓ supportTest a b L E La Lb k p' n' := by
  simp only [supportTest, positive_append, negative_append]
  ac_rfl

private theorem binary_labels {A : D} (M : StableListAlgebra A)
    (leaf : (R).instances 0 ⟶ M.algebra.carrier)
    (r : W ⟶ (R).ruleObject (P).a 2) :
    (r ≫ ruleConstructor R P 2) ≫ DerivationFiniteSupport.collect R M P (F.initial _ _) leaf =
      prod.lift
        ((r ≫ pullback.snd _ _ ≫ prod.fst) ≫ DerivationFiniteSupport.collect R M P (F.initial _ _) leaf)
        ((r ≫ pullback.snd _ _ ≫ prod.snd) ≫ DerivationFiniteSupport.collect R M P (F.initial _ _) leaf)
        ≫ M.append := by
  let f := DerivationFiniteSupport.collect R M P (F.initial _ _) leaf
  let j := r ≫ pullback.snd ((R).premises 2) (finitePowerMap (P).a.hom 2)
  have h : j ≫ prod.map f f = prod.lift ((j ≫ prod.fst) ≫ f) ((j ≫ prod.snd) ≫ f) := by
    apply prod.hom_ext <;> simp [Category.assoc]
  erw [Category.assoc r _ (DerivationFiniteSupport.collect R M P (F.initial _ _) leaf),
    DerivationFiniteSupport.binary_collect]
  have ha := congrArg (· ≫ M.append) h
  simp only [f, j, Category.assoc] at ha ⊢
  exact ha

/-- The binary rule takes the proof of the antecedent first and the proof of
the implication second, over the same list of atoms. -/
theorem modusPonens (k : W ⟶ Ls) (r : W ⟶ (R).ruleObject (P).a 2)
    (ih₁ : invariant F a b L E La Lb k (r ≫ pullback.snd _ _ ≫ prod.fst) = ⊤)
    (ih₂ : invariant F a b L E La Lb k (r ≫ pullback.snd _ _ ≫ prod.snd) = ⊤) :
    invariant F a b L E La Lb k (r ≫ ruleConstructor R P 2) = ⊤ := by
  let q := r ≫ pullback.fst ((R).premises 2) (finitePowerMap (P).a.hom 2)
  let j := r ≫ pullback.snd ((R).premises 2) (finitePowerMap (P).a.hom 2)
  let x := r ≫ pullback.snd ((R).premises 2) (finitePowerMap (P).a.hom 2) ≫ prod.fst
  let y := r ≫ pullback.snd ((R).premises 2) (finitePowerMap (P).a.hom 2) ≫ prod.snd
  have h : q ≫ prod.lift prod.fst (S).implicationConstructor = j ≫ prod.map (P).a.hom (P).a.hom := by
    exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)
  have hx : x ≫ (P).a.hom = q ≫ prod.fst := by
    simpa only [x, j, Category.assoc, prod.lift_fst, prod.map_fst] using congrArg (· ≫ prod.fst) h.symm
  have hy : y ≫ (P).a.hom = q ≫ (S).implicationConstructor := by
    simpa only [y, j, Category.assoc, prod.lift_snd, prod.map_snd] using congrArg (· ≫ prod.snd) h.symm
  have hc : (r ≫ ruleConstructor R P 2) ≫ (P).a.hom = q ≫ prod.snd := by
    erw [Category.assoc, conclusion]
    exact (Category.assoc _ _ _).symm
  have h₁ := (invariant_iff F a b L E La Lb k x).mp ih₁
  have h₂ := (invariant_iff F a b L E La Lb k y).mp ih₂
  rw [hy, ParameterizedBooleanValuation.evaluate_implication_input, implies_eq, ← hx] at h₂
  apply (invariant_iff F a b L E La Lb _ _).mpr
  rw [hc]
  dsimp only [positiveLabels, negativeLabels, signedSupport] at h₁ h₂ ⊢
  erw [binary_labels, binary_labels, supportTest_append]
  exact (inf_le_inf_right _ h₁).trans (le_himp_iff'.mp h₂)

/-- The Boolean predicate on the pullback of the original proof carrier to the list parameter. -/
def predicate : Ls ⨯ (P).a.left ⟶ Two D :=
  invariant F a b L E La Lb prod.fst prod.snd

theorem predicate_at (k : W ⟶ Ls) (d : W ⟶ (P).a.left) :
    prod.lift k d ≫ predicate F a b L E La Lb = invariant F a b L E La Lb k d := by
  rw [predicate, invariant_comp, prod.lift_fst, prod.lift_snd]

/-- The signed proof algebra pulled back to the slice over the list of atoms. -/
abbrev parameterizedProofs := ParameterizedProofInduction.withParameter L.algebra.carrier R P

/-- Slice induction makes the support implication true on every parameter and derivation. -/
theorem sound (initial : IsInitial (parameterizedProofs F a b L)) :
    predicate F a b L E La Lb = Two.constant _ true := by
  apply ParameterizedProofInduction.induction Ls R P initial
  · intro W k r
    rw [predicate_at, Two.comp_constant]
    exact nullary_rule F a b L E La Lb k r
  · intro W k r ih
    erw [predicate_at, Two.comp_constant] at ih ⊢
    exact generalization F a b L E La Lb k r ih
  · intro W k r ih₁ ih₂
    erw [predicate_at, Two.comp_constant] at ih₁ ih₂ ⊢
    exact modusPonens F a b L E La Lb k r ih₁ ih₂

/-- The two signed tests imply truth of the conclusion at any generalized element. -/
theorem value_of_tests (initial : IsInitial (parameterizedProofs F a b L))
    (k : W ⟶ Ls) (d : W ⟶ (P).a.left)
    (hp : positive L E La a.arrow k (d ≫ positiveLabels F a b La) = ⊤)
    (hn : negative L E Lb b.arrow k (d ≫ negativeLabels F a b Lb) = ⊤) :
    (v) k (d ≫ (P).a.hom) = ⊤ := by
  have he := congrArg (prod.lift k d ≫ ·) (sound F a b L E La Lb initial)
  rw [predicate_at, Two.comp_constant] at he
  have bound := (invariant_iff F a b L E La Lb k d).mp he
  rw [supportTest, hp, hn, inf_idem] at bound
  exact top_unique bound

/-- Entrywise inclusion of the concatenated positive labels in the object of atoms. -/
def commonSupport (d e : W ⟶ (P).a.left) : W ⟶ Ls :=
  prod.lift (d ≫ positiveLabels F a b La) (e ≫ positiveLabels F a b La) ≫
    La.append ≫ mapLabels La L a.arrow

include Lb in
/-- Both derivations have true conclusions under the single valuation determined by their combined
positive labels. The parameter object and the two formula conclusions are arbitrary. -/
theorem common_truth (initial : IsInitial (parameterizedProofs F a b L))
    (hd : a ⊓ b = ⊥) (d e : W ⟶ (P).a.left) :
    (v) (commonSupport F a b L La d e) (d ≫ (P).a.hom) = ⊤ ∧
      (v) (commonSupport F a b L La d e) (e ≫ (P).a.hom) = ⊤ := by
  let r := prod.lift (d ≫ positiveLabels F a b La) (e ≫ positiveLabels F a b La) ≫ La.append
  let k := r ≫ mapLabels La L a.arrow
  have hp : positive L E La a.arrow k r = ⊤ := positive_of_covers L E La a.arrow k r
    (fun _ _ => le_rfl)
  change positive L E La a.arrow k (_ ≫ La.append) = ⊤ at hp
  rw [positive_append, inf_eq_top_iff] at hp
  have hn (n : W ⟶ Lb.algebra.carrier) : negative L E Lb b.arrow k n = ⊤ := by
    apply negative_of_excludes
    intro Y i y
    simpa only [k, Category.assoc] using negative_absent_general E a b L La hd y (i ≫ r)
  have hk : commonSupport F a b L La d e = k := (Category.assoc _ _ _).symm
  rw [hk]
  exact ⟨value_of_tests F a b L E La Lb initial k d hp.1 (hn _),
    value_of_tests F a b L E La Lb initial k e hp.2 (hn _)⟩

include Lb in
theorem supportSound (initial : IsInitial (parameterizedProofs F a b L)) : SupportSound F a b L E La := by
  intro W p k hp hn
  let d := p ≫ pullback.fst (P).a.hom (S).sentenceInclusion
  have pos := positive_of_covers L E La a.arrow k (d ≫ positiveLabels F a b La)
    (by intro Y i x; simpa only [d, sentenceSupport, Category.assoc] using hp i x)
  have neg := negative_of_excludes L E Lb b.arrow k (d ≫ negativeLabels F a b Lb) hn
  have hv := value_of_tests F a b L E La Lb initial k d pos neg
  have hc : d ≫ (P).a.hom = (p ≫ signedConclusion F a b) ≫ (S).sentenceInclusion := by
    exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)
  rw [hc] at hv
  exact (evaluate_sentence F L E k (p ≫ signedConclusion F a b)).trans hv

include E La Lb in
/-- Proposition 4.9 for a signed proof algebra initial in the slice over the list of atoms. -/
theorem signedTheory (initial : IsInitial (parameterizedProofs F a b L)) (hd : a ⊓ b = ⊥) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val ∧
      ((F.presentation X).EssentiallyIncomplete (SignedFirstOrder.theory F a b) ↔
        SubobjectInseparable a b) := by
  have valid : SupportSound F a b L E La := supportSound F a b L E La Lb initial
  exact ⟨consistent_of_support_soundness F a b L E La hd valid,
    essential_incomplete_iff_of_support_soundness F a b L E La hd valid⟩

end CategoricalEssentialIncompleteness.V46.SignedSupportSoundness
