module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Filtered.Connected

/-! Exact sequential colimits in parameter slices. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SequentialSliceColimits
universe u v
variable (C : Type u) [Category.{v} C] [HasColimitsOfShape ℕ C] [HasFiniteLimits C]
  [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)]

theorem limPreservesSequential (J : Type) [SmallCategory J] [FinCategory J] :
    PreservesColimitsOfShape ℕ (lim : (J ⥤ C) ⥤ C) := by
  constructor
  intro F
  let e : colimit (F ⋙ lim) ≅ limit (colimit F) :=
    colim.mapIso (limitFlipIsoCompLim F).symm ≪≫
    preservesLimitIso colim F.flip ≪≫ lim.mapIso (colimitIsoFlipCompColim F).symm
  have he : colimit.post F lim = e.hom := by
    apply colimit.hom_ext
    intro n
    apply limit.hom_ext
    intro j
    simp [e, Category.assoc]
  have : IsIso (colimit.post F lim) := he ▸ inferInstanceAs (IsIso e.hom)
  exact preservesColimit_of_isIso_post lim F

omit [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)] [HasColimitsOfShape ℕ C] in
theorem sliceHasFiniteLimits (P : C) : HasFiniteLimits (Over P) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

theorem sliceColimPreservesFiniteLimits (P : C) :
    PreservesFiniteLimits (colim : (ℕ ⥤ Over P) ⥤ Over P) := by
  let : IsConnected ℕ := IsFiltered.isConnected ℕ
  let G : (ℕ ⥤ Over P) ⥤ Over P := colim
  have h : PreservesLimitsOfShape WalkingCospan (G ⋙ Over.forget P) :=
    preservesLimitsOfShape_of_natIso (preservesColimitNatIso (J := ℕ) (Over.forget P)).symm
  let : PreservesLimitsOfShape WalkingCospan G :=
    preservesLimitsOfShape_of_reflects_of_preserves G (Over.forget P)
  let t := ⊤_ (Over P)
  let ht : IsTerminal ((Functor.const ℕ).obj t) := terminalIsTerminal.isTerminalObj (Functor.const ℕ) t
  let e : G.obj (⊤_ (ℕ ⥤ Over P)) ≅ t :=
    G.mapIso (terminalIsTerminal.uniqueUpToIso ht) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone ℕ t)
  let := preservesTerminal_of_iso G e
  let := preservesLimitsOfShape_pempty_of_preservesTerminal G
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks G

/-- A varying map into P and a fixed base change u form a cospan in C. -/
def baseChangeCospan {P Q : C} (u : Q ⟶ P) : Over P ⥤ WalkingCospan ⥤ C where
  obj A := cospan A.hom u
  map f := cospanHomMk (𝟙 _) f.left (𝟙 _) (by simp) (by simp)
  map_id A := by ext j; rcases j with _ | (_ | _) <;> rfl
  map_comp f g := by ext j; rcases j with _ | (_ | _) <;> simp [cospanHomMk]

omit [HasColimitsOfShape ℕ C] [HasFiniteLimits C] [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)] in
theorem constantPreservesSequential {B : Type*} [Category* B] (X : C) :
    PreservesColimitsOfShape ℕ ((Functor.const B).obj X) := by
  let : IsConnected ℕ := IsFiltered.isConnected ℕ
  constructor
  intro F
  constructor
  intro c _
  exact ⟨by
    change IsColimit (constCocone ℕ X)
    exact isColimitConstCocone ℕ X⟩

omit [HasColimitsOfShape ℕ C] [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)] in
theorem cospanPreservesSequential {P Q : C} (u : Q ⟶ P) :
    PreservesColimitsOfShape ℕ (baseChangeCospan C u) := by
  apply preservesColimitsOfShape_of_evaluation
  intro j
  rcases j with _ | (_ | _)
  · exact constantPreservesSequential C P
  · exact inferInstanceAs (PreservesColimitsOfShape ℕ (Over.forget P))
  · exact constantPreservesSequential C Q

/-- The domain of a reindexed object is the limit of its base-change cospan. -/
def baseChangeIso {P Q : C} (u : Q ⟶ P) :
    baseChangeCospan C u ⋙ lim ≅ Over.pullback u ⋙ Over.forget Q :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply pullback.hom_ext
    · exact (limMap_π ((baseChangeCospan C u).map f) WalkingCospan.left).trans (by simp; rfl)
    · exact (limMap_π ((baseChangeCospan C u).map f) WalkingCospan.right).trans (by simp; change _ ≫ 𝟙 _ = _; rw [Category.comp_id]; rfl))

theorem pullbackPreservesSequential {P Q : C} (u : Q ⟶ P) :
    PreservesColimitsOfShape ℕ (Over.pullback u) := by
  let := cospanPreservesSequential C u
  let := limPreservesSequential C WalkingCospan
  let : PreservesColimitsOfShape ℕ (Over.pullback u ⋙ Over.forget Q) :=
    preservesColimitsOfShape_of_natIso (baseChangeIso C u)
  exact preservesColimitsOfShape_of_reflects_of_preserves (Over.pullback u) (Over.forget Q)

end CategoricalEssentialIncompleteness.V46.SequentialSliceColimits
