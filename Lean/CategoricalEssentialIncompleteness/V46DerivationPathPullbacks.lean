module

public import CategoricalEssentialIncompleteness.V46RuleStackFunctorComparison

/-! # Reindexing paths from the empty stack to a singleton judgment -/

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
local notation "G" => graph h R

def endpointIso (F : C) : K.obj (stack (F := F) L ⨯ stack (F := F) L) ≅
    stack (F := K.obj F) M ⨯ stack (F := K.obj F) M :=
  asIso (prodComparison K _ _) ≪≫ prod.mapIso (stackIso h F) (stackIso h F)

abbrev endpoints := InternalGraphPaths.endpoints (L (∐ edge L R)) (L (stack (F := F) L)) (source L R) (target L R)
abbrev bounds (F : C) := prod.lift ((L F).emptyWord F) (L F).singleton

@[reassoc] theorem endpoints_square : K.map (endpoints R) ≫ (endpointIso h F).hom =
    (G).pathsIso.hom ≫ endpoints (L := M) (S) := by
  apply prod.hom_ext
  · rw [Category.assoc (G).pathsIso.hom]
    refine Eq.trans ?_ (G).pathsIso_source.symm
    simp [endpointIso, InternalGraphPaths.source, K.map_comp]
    rfl
  · rw [Category.assoc (G).pathsIso.hom]
    refine Eq.trans ?_ (G).pathsIso_target.symm
    simp [endpointIso, InternalGraphPaths.target, K.map_comp]
    rfl

omit [PreservesFiniteCoproducts K] in
theorem bounds_square : K.map (bounds (L := L) F) ≫ (endpointIso h F).hom =
    (𝟙 (K.obj F)) ≫ bounds (L := M) (K.obj F) := by
  apply prod.hom_ext
  · simp only [bounds, endpointIso, Iso.trans_hom, asIso_hom, prod.mapIso_hom, Category.assoc,
      prod.map_fst, prodComparison_fst_assoc, ← K.map_comp_assoc, prod.lift_fst, Category.id_comp]
    exact (h.compare F).map_empty
  · simp only [bounds, endpointIso, Iso.trans_hom, asIso_hom, prod.mapIso_hom, Category.assoc,
      prod.map_snd, prodComparison_snd_assoc, ← K.map_comp_assoc, prod.lift_snd, Category.id_comp]
    exact (h.compare F).singleton.trans (Category.id_comp _)

def proofIso : K.obj (derivations L R).left ≅ (derivations M (S)).left :=
  PreservesPullback.iso K (endpoints R) (bounds (L := L) F) ≪≫
    asIso (pullback.map _ _ _ _ (G).pathsIso.hom (𝟙 _) (endpointIso h F).hom
      (endpoints_square h R) (bounds_square h))

@[reassoc] theorem proofIso_path : (proofIso h R).hom ≫ proofPath M (S) = K.map (proofPath L R) ≫ (G).pathsIso.hom := by
  simp [proofIso, proofPath]
  rfl
@[reassoc] theorem proofIso_conclusion : (proofIso h R).hom ≫ (derivations M (S)).hom = K.map (derivations L R).hom := by
  simp [proofIso, derivations]
  rfl

def proofFamilyIso : (Over.post K).obj (derivations L R) ≅ derivations M (S) :=
  Over.isoMk (proofIso h R) (proofIso_conclusion h R)

end CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
