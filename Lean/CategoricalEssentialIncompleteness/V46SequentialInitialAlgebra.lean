module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-! Initial algebras from colimits of the countable initial chain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SequentialInitialAlgebra

universe v u
variable {C : Type u} [Category.{v} C] (H : C ⥤ C) {Z : C} (z : IsInitial Z)

/-- The objects of the initial chain, started at a chosen initial object. -/
def stage (Z : C) : ℕ → C
  | 0 => Z
  | n + 1 => H.obj (stage Z n)

def step : (n : ℕ) → stage H Z n ⟶ stage H Z (n + 1)
  | 0 => z.to _
  | n + 1 => H.map (step n)

def chain : ℕ ⥤ C := Functor.ofSequence (step H z)

def fold (B : Endofunctor.Algebra H) : (n : ℕ) → stage H Z n ⟶ B.a
  | 0 => z.to _
  | n + 1 => H.map (fold B n) ≫ B.str

theorem step_fold (B : Endofunctor.Algebra H) (n : ℕ) :
    step H z n ≫ fold H z B (n+1) = fold H z B n := by
  induction n with
  | zero => apply z.hom_ext
  | succ n ih =>
    change H.map (step H z n) ≫ H.map (fold H z B (n+1)) ≫ B.str = _
    rw [← Category.assoc, ← H.map_comp, ih]
    rfl

def foldCocone (B : Endofunctor.Algebra H) : Cocone (chain H z) where
  pt := B.a
  ι := NatTrans.ofSequence (F := chain H z) (G := (Functor.const ℕ).obj B.a) (fold H z B) (fun n => by simpa [chain, Category.comp_id] using step_fold H z B n)

variable (c : Cocone (chain H z)) (hc : IsColimit c)

def tailCocone : Cocone (chain H z ⋙ H) where
  pt := c.pt
  ι := NatTrans.ofSequence (F := chain H z ⋙ H) (G := (Functor.const ℕ).obj c.pt) (fun n => c.ι.app (n+1)) (fun n => by
    simpa [chain, step, Category.comp_id] using c.w (homOfLE (Nat.le_add_right (n+1) 1)))

variable [PreservesColimit (chain H z) H]

def algebra : Endofunctor.Algebra H where
  a := c.pt
  str := (isColimitOfPreserves H hc).desc (tailCocone H z c)

@[reassoc]
theorem leg_str (n : ℕ) :
    H.map (c.ι.app n) ≫ (algebra H z c hc).str = c.ι.app (n+1) :=
  (isColimitOfPreserves H hc).fac (tailCocone H z c) n

def isInitial : IsInitial (algebra H z c hc) :=
  IsInitial.ofUniqueHom (fun B => {
    f := hc.desc (foldCocone H z B)
    h := by
      apply (isColimitOfPreserves H hc).hom_ext
      intro n
      change H.map (c.ι.app n) ≫ H.map _ ≫ _ = H.map (c.ι.app n) ≫ _ ≫ _
      rw [leg_str_assoc, ← Category.assoc, ← H.map_comp, hc.fac, hc.fac]
      rfl }) (fun B f => by
    apply Endofunctor.Algebra.ext
    apply hc.hom_ext
    intro n
    rw [hc.fac]
    change c.ι.app n ≫ f.f = fold H z B n
    induction n with
    | zero => apply z.hom_ext
    | succ n ih =>
      rw [← leg_str H z c hc n, Category.assoc, ← f.h, ← Category.assoc, ← H.map_comp, ih]
      rfl)

theorem structure_isIso : IsIso (algebra H z c hc).str :=
  Endofunctor.Algebra.Initial.str_isIso (isInitial H z c hc)

/-- Existence when the category has an initial object and sequential colimits. -/
def initialAlgebra [HasInitial C] [HasColimitsOfShape ℕ C] [PreservesColimitsOfShape ℕ H] :
    Σ A : Endofunctor.Algebra H, IsInitial A :=
  let z₀ := initialIsInitial (C := C)
  let d := colimit.cocone (chain H z₀)
  let hd := colimit.isColimit (chain H z₀)
  ⟨algebra H z₀ d hd, isInitial H z₀ d hd⟩

section Reindex
universe v' u'
variable {D : Type u'} [Category.{v'} D] (K : D ⥤ D) (U : C ⥤ D)
  (e : U ⋙ K ≅ H ⋙ U) (uz : IsInitial (U.obj Z))

/-- Change of coefficients identifies every finite stage of the two chains. -/
def stageIso : (n : ℕ) → stage K (U.obj Z) n ≅ U.obj (stage H Z n)
  | 0 => Iso.refl _
  | n+1 => K.mapIso (stageIso n) ≪≫ e.app _

omit [PreservesColimit (chain H z) H] in
theorem step_stageIso (n : ℕ) :
    step K uz n ≫ (stageIso H K U e (Z := Z) (n+1)).hom =
      (stageIso H K U e n).hom ≫ U.map (step H z n) := by
  induction n with
  | zero => apply uz.hom_ext
  | succ n ih =>
    change K.map (step K uz n) ≫ K.map (stageIso H K U e (n+1)).hom ≫ e.hom.app _ =
      (K.map (stageIso H K U e n).hom ≫ e.hom.app _) ≫ U.map (H.map (step H z n))
    rw [← Category.assoc, ← K.map_comp, ih, K.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (e.hom.naturality (step H z n))

def chainIso : chain K uz ≅ chain H z ⋙ U :=
  NatIso.ofComponents (stageIso H K U e) (fun {_ _} f =>
    (NatTrans.ofSequence (F := chain K uz) (G := chain H z ⋙ U)
      (fun n => (stageIso H K U e n).hom)
      (fun n => by simpa [chain] using step_stageIso H z K U e uz n)).naturality f)

def reindexedCocone : Cocone (chain K uz) :=
  (Cocone.precompose (chainIso H z K U e uz).hom).obj (U.mapCocone c)

def reindexedColimit [PreservesColimit (chain H z) U] :
    IsColimit (reindexedCocone H z c K U e uz) :=
  (IsColimit.precomposeHomEquiv (chainIso H z K U e uz) _).symm (isColimitOfPreserves U hc)

def mapAlgebra (A : Endofunctor.Algebra H) : Endofunctor.Algebra K where
  a := U.obj A.a
  str := e.hom.app A.a ≫ U.map A.str

variable [PreservesColimit (chain H z) U] [PreservesColimit (chain K uz) K]

/-- The actual transported algebra structure on the reindexed carrier is initial. -/
def reindexedIsInitial : IsInitial (mapAlgebra H K U e (algebra H z c hc)) := by
  let d := reindexedCocone H z c K U e uz
  let hd := reindexedColimit H z c hc K U e uz
  apply (isInitial K uz d hd).ofIso
  refine Endofunctor.Algebra.isoMk (A₀ := algebra K uz d hd) (A₁ := mapAlgebra H K U e (algebra H z c hc)) (Iso.refl _) ?_
  change K.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
  rw [K.map_id, Category.id_comp, Category.comp_id]
  apply (isColimitOfPreserves K hd).hom_ext
  intro n
  change K.map (d.ι.app n) ≫ (mapAlgebra H K U e (algebra H z c hc)).str =
    K.map (d.ι.app n) ≫ (algebra K uz d hd).str
  rw [leg_str]
  change K.map ((stageIso H K U e n).hom ≫ U.map (c.ι.app n)) ≫
    e.hom.app _ ≫ U.map (algebra H z c hc).str =
    (K.map (stageIso H K U e n).hom ≫ e.hom.app _) ≫ U.map (c.ι.app (n+1))
  rw [K.map_comp, Category.assoc, Category.assoc]
  apply congrArg (_ ≫ ·)
  have hn := e.hom.naturality (c.ι.app n)
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, hn, Category.assoc]
  change _ ≫ U.map (H.map (c.ι.app n)) ≫ U.map _ = _
  rw [← U.map_comp, leg_str]
  rfl

end Reindex
end CategoricalEssentialIncompleteness.V46.SequentialInitialAlgebra
