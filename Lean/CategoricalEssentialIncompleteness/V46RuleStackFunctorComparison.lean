module

public import CategoricalEssentialIncompleteness.V46ListPreservingFunctors
public import CategoricalEssentialIncompleteness.V46GraphPathFunctorLaws
public import CategoricalEssentialIncompleteness.V46FiniteInferenceEvaluation

/-! # The graph of reindexed finite rules

A functor preserving finite limits, finite coproducts, and lists
preserves the stack of judgments, the arity coproduct of rule edges,
and both endpoint morphisms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
open RuleStackPaths FiniteRuleTransport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable {K : C ⥤ D} [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable {L : (X : C) → StableListAlgebra X} {M : (Y : D) → StableListAlgebra Y}
variable (h : PreservesListAlgebras K L M) {F : C} {N : ℕ} (R : RulePresentation F N)
local notation "S" => mappedRules K R

abbrev stackIso (F : C) := (h.compare F).words

omit [PreservesFiniteCoproducts K] in
@[reassoc] theorem premises (F : C) (n : ℕ) :
    K.map (premisesWord L F n) ≫ (h.compare F).words.hom = (powerIso K F n).hom ≫ premisesWord M (K.obj F) n := by
  induction n with
  | zero => exact (h.compare F).nil
  | succ n ih =>
    cases n with
    | zero => exact (h.compare F).singleton
    | succ n =>
      change K.map ((L F).concat (prod.fst ≫ premisesWord L F (n+1)) (prod.snd ≫ (L F).singleton)) ≫ _ =
        (powerIso K F (n+2)).hom ≫ (M (K.obj F)).concat (prod.fst ≫ premisesWord M (K.obj F) (n+1))
          (prod.snd ≫ (M (K.obj F)).singleton)
      rw [(h.compare F).mapConcat, StableListAlgebra.comp_concat]
      apply congrArg₂ (M (K.obj F)).concat
      · simp [powerIso, K.map_comp, ih]
      · simp [powerIso, K.map_comp, (h.compare F).singleton]

def edgeIso (i : Fin (N+1)) : K.obj (edge L R i) ≅ edge M (S) i :=
  asIso (prodComparison K _ _) ≪≫ prod.mapIso (Iso.refl _) (stackIso h F)

omit [PreservesFiniteCoproducts K] in
@[reassoc] theorem edgeIso_rule (i : Fin (N+1)) :
    (edgeIso h R i).hom ≫ prod.fst = K.map (prod.fst : edge L R i ⟶ R.instances i) := by simp [edgeIso]
omit [PreservesFiniteCoproducts K] in
@[reassoc] theorem edgeIso_stack (i : Fin (N+1)) :
    (edgeIso h R i).hom ≫ prod.snd = K.map (prod.snd : edge L R i ⟶ _) ≫ (stackIso h F).hom := by simp [edgeIso]

def edgesIso : K.obj (∐ edge L R) ≅ ∐ edge M (S) :=
  (asIso (sigmaComparison K (edge L R))).symm ≪≫ Sigma.mapIso (edgeIso h R)

@[reassoc] theorem edgesIso_injection (i : Fin (N+1)) :
    K.map (Sigma.ι (edge L R) i) ≫ (edgesIso h R).hom = (edgeIso h R i).hom ≫ Sigma.ι (edge M (S)) i := by
  simp [edgesIso]

theorem source_square : K.map (source L R) ≫ (stackIso h F).hom = (edgesIso h R).hom ≫ source M (S) := by
  apply FiniteInferenceEvaluation.mapSum_hom_ext K (edge L R)
  intro i
  rw [← K.map_comp_assoc, source_injection, edgesIso_injection_assoc, source_injection, (h.compare F).mapConcat,
    StableListAlgebra.comp_concat]
  apply congrArg₂ (M (K.obj F)).concat
  · exact (edgeIso_stack h R i).symm
  · change K.map (prod.fst ≫ R.premises i ≫ premisesWord L F i) ≫ (h.compare F).words.hom =
      (edgeIso h R i).hom ≫ prod.fst ≫ (K.map (R.premises i) ≫ (powerIso K F i).hom) ≫ premisesWord M (K.obj F) i
    simp only [K.map_comp, Category.assoc, premises, edgeIso_rule_assoc]

theorem target_square : K.map (target L R) ≫ (stackIso h F).hom = (edgesIso h R).hom ≫ target M (S) := by
  apply FiniteInferenceEvaluation.mapSum_hom_ext K (edge L R)
  intro i
  rw [← K.map_comp_assoc, target_injection, edgesIso_injection_assoc, target_injection, (h.compare F).mapConcat,
    StableListAlgebra.comp_concat]
  apply congrArg₂ (M (K.obj F)).concat
  · exact (edgeIso_stack h R i).symm
  · change K.map (prod.fst ≫ R.conclusion i ≫ (L F).singleton) ≫ (h.compare F).words.hom =
      (edgeIso h R i).hom ≫ prod.fst ≫ K.map (R.conclusion i) ≫ (M (K.obj F)).singleton
    simp only [K.map_comp, Category.assoc, (h.compare F).singleton, edgeIso_rule_assoc, Iso.refl_hom, Category.id_comp]

def graph : InternalGraphPaths.FunctorComparison K (L (∐ edge L R)) (L (stack (F := F) L))
    (M (∐ edge M (S))) (M (stack (F := K.obj F) M)) (source L R) (target L R) (source M (S)) (target M (S)) where
  edge := edgesIso h R
  vertex := stackIso h F
  edges := h.atIso _
  vertices := h.atIso _
  source := source_square h R
  target := target_square h R

end CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
