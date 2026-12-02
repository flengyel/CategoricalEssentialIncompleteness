module

public import CategoricalEssentialIncompleteness.V46SyntaxMappedBranches

/-! # The native syntax polynomial under a functor preserving finite products and coproducts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
open FiniteRuleTransport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable (K : C ⥤ D) [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable {A B : C} {A' B' : D}

def productImageIso (a : K.obj A ≅ A') (b : K.obj B ≅ B') : K.obj (A ⨯ B) ≅ A' ⨯ B' :=
  asIso (prodComparison K A B) ≪≫ prod.mapIso a b

def sumImageIso (a : K.obj A ≅ A') (b : K.obj B ≅ B') : K.obj (A ⨿ B) ≅ A' ⨿ B' :=
  (asIso (coprodComparison K A B)).symm ≪≫ coprod.mapIso a b

omit [Regular C] [Regular D] [PreservesFiniteLimits K] in
@[reassoc] theorem sumImage_left (a : K.obj A ≅ A') (b : K.obj B ≅ B') :
    K.map coprod.inl ≫ (sumImageIso K a b).hom = a.hom ≫ coprod.inl := by
  simp [sumImageIso, map_inl_inv_coprodComparison_assoc]
omit [Regular C] [Regular D] [PreservesFiniteLimits K] in
@[reassoc] theorem sumImage_right (a : K.obj A ≅ A') (b : K.obj B ≅ B') :
    K.map coprod.inr ≫ (sumImageIso K a b).hom = b.hom ≫ coprod.inr := by
  simp [sumImageIso, map_inr_inv_coprodComparison_assoc]

variable {X : C × C} {Y : D × D} (e : (K.prod K).obj X ≅ Y)
def termSortIso : K.obj X.1 ≅ Y.1 := (CategoryTheory.Prod.fst D D).mapIso e
def formulaSortIso : K.obj X.2 ≅ Y.2 := (CategoryTheory.Prod.snd D D).mapIso e

def termPowerImageIso (n : ℕ) : K.obj (termPower X n) ≅ termPower Y n :=
  (K.mapIso (termPowerIso X n)).symm ≪≫ powerIso K X.1 n ≪≫
    ForwardRuleRelabelling.powerIsoOfIso (termSortIso K e) n ≪≫ termPowerIso Y n

variable (σ : ℕ → C)
local notation "σ₀" => fun n => K.obj (σ n)
def symbolImageIso (n : ℕ) : K.obj (symbol X σ n) ≅ symbol Y (σ₀) n :=
  productImageIso K (Iso.refl _) (termPowerImageIso K e n)

def symbolSumImageIso : (d : ℕ) → K.obj (symbolSum X σ d) ≅ symbolSum Y (σ₀) d
  | 0 => symbolImageIso K e σ 0
  | d+1 => sumImageIso K (symbolSumImageIso d) (symbolImageIso K e σ (d+1))

@[reassoc] theorem includeSymbol_image (d n : ℕ) (hn : n ≤ d) :
    K.map (includeSymbol X σ d n hn) ≫ (symbolSumImageIso K e σ d).hom =
    (symbolImageIso K e σ n).hom ≫ includeSymbol Y (σ₀) d n hn := by
  induction d with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    simp [includeSymbol, symbolSumImageIso]
  | succ d ih =>
    by_cases hl : n ≤ d
    · rw [includeSymbol_before X σ hl, includeSymbol_before Y (σ₀) hl, K.map_comp, Category.assoc, symbolSumImageIso, sumImage_left,
        ← Category.assoc, ih hl, Category.assoc]
    · obtain rfl : n = d+1 := by omega
      rw [includeSymbol_last, includeSymbol_last]
      exact sumImage_right K _ _

variable (V : C) (π : ℕ → C) {d : ℕ}
local notation "v₀" => K.obj V
local notation "π₀" => fun n => K.obj (π n)
def nativeMonomialImage : (t : Constructor d) → K.obj (nativeMonomial V σ π X t) ≅ nativeMonomial v₀ (σ₀) (π₀) Y t
  | .variable => Iso.refl _
  | .function n => symbolImageIso K e σ n
  | .relation n => symbolImageIso K e π n
  | .equality => productImageIso K (termSortIso K e) (termSortIso K e)
  | .negation => formulaSortIso K e
  | .implication => productImageIso K (formulaSortIso K e) (formulaSortIso K e)
  | .quantification => productImageIso K (Iso.refl _) (formulaSortIso K e)

def termInputImage (d : ℕ) : K.obj (termInputs V σ X d) ≅ termInputs v₀ (σ₀) Y d :=
  sumImageIso K (Iso.refl _) (symbolSumImageIso K e σ d)

def formulaInputImage (d : ℕ) : K.obj (formulaInputs V π X d) ≅ formulaInputs v₀ (π₀) Y d :=
  sumImageIso K (sumImageIso K (sumImageIso K (sumImageIso K (productImageIso K (termSortIso K e) (termSortIso K e))
    (symbolSumImageIso K e π d)) (formulaSortIso K e)) (productImageIso K (formulaSortIso K e) (formulaSortIso K e)))
    (productImageIso K (Iso.refl _) (formulaSortIso K e))

def allInputsImage (d : ℕ) : K.obj (allInputs V σ π X d) ≅ allInputs v₀ (σ₀) (π₀) Y d :=
  sumImageIso K (termInputImage K e σ V d) (formulaInputImage K e V π d)

@[reassoc] theorem nativeConstructor_image (t : Constructor d) :
    K.map (nativeConstructor V σ π X t) ≫ (allInputsImage K e σ V π d).hom =
      (nativeMonomialImage K e σ V π t).hom ≫ nativeConstructor v₀ (σ₀) (π₀) Y t := by
  cases t <;> simp only [nativeConstructor, allInputsImage, termInputImage, formulaInputImage, nativeMonomialImage,
    K.map_comp, Category.assoc, sumImage_left, sumImage_right, sumImage_left_assoc, sumImage_right_assoc, includeSymbol_image_assoc] <;> rfl

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
