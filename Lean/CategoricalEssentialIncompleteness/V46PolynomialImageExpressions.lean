module

public import CategoricalEssentialIncompleteness.V46SyntaxPolynomialImages

/-! # Syntax polynomials whose coefficients are images under a functor -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]

/-- Two expressions use the same products, coproducts and recursive sorts.
Every coefficient on the right is the image of its coefficient on the left. -/
inductive ExpressionImage (K : C ⥤ D) : SyntaxPolynomial C → SyntaxPolynomial D → Type (max u u')
  | term : ExpressionImage K .term .term
  | formula : ExpressionImage K .formula .formula
  | coefficient (A : C) : ExpressionImage K (.coefficient A) (.coefficient (K.obj A))
  | unit : ExpressionImage K .unit .unit
  | product {p p' q q'} : ExpressionImage K p p' → ExpressionImage K q q' →
      ExpressionImage K (.product p q) (.product p' q')
  | sum {p p' q q'} : ExpressionImage K p p' → ExpressionImage K q q' →
      ExpressionImage K (.sum p q) (.sum p' q')

namespace ExpressionImage
variable (K : C ⥤ D)
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable {X : C × C} {Y : D × D} (e : (K.prod K).obj X ≅ Y)

def evalIso {p q} (i : ExpressionImage K p q) : K.obj (p.eval.obj X) ≅ q.eval.obj Y :=
  match i with
  | .term => termSortIso K e
  | .formula => formulaSortIso K e
  | .coefficient _ => Iso.refl _
  | .unit => asIso (terminalComparison K)
  | .product i j => productImageIso K (evalIso i) (evalIso j)
  | .sum i j => sumImageIso K (evalIso i) (evalIso j)

theorem evalIso_hom {p q} (i : ExpressionImage K p q) :
    (evalIso K (Iso.refl ((K.prod K).obj X)) i).hom ≫ q.eval.map e.hom = (evalIso K e i).hom := by
  induction i with
  | term => exact Category.id_comp _
  | formula => exact Category.id_comp _
  | coefficient A => exact Category.comp_id _
  | unit => exact Category.comp_id _
  | product i j hi hj =>
    change (_ ≫ prod.map _ _) ≫ prod.map _ _ = _ ≫ prod.map _ _
    rw [Category.assoc, prod.map_map, hi, hj]
  | sum i j hi hj =>
    change (_ ≫ coprod.map _ _) ≫ coprod.map _ _ = _ ≫ coprod.map _ _
    rw [Category.assoc, coprod.map_map, hi, hj]

variable {p q : SyntaxPolynomial C} {p' q' : SyntaxPolynomial D}
def algebra (i : ExpressionImage K p p') (j : ExpressionImage K q q')
    (A : Endofunctor.Algebra (SyntaxPolynomial.jointFunctor p q)) :
    Endofunctor.Algebra (SyntaxPolynomial.jointFunctor p' q') where
  a := (K.prod K).obj A.a
  str := ((evalIso K (Iso.refl _) i).inv ≫ K.map A.str.1, (evalIso K (Iso.refl _) j).inv ≫ K.map A.str.2)

def power {p p'} (i : ExpressionImage K p p') : (n : ℕ) →
    ExpressionImage K (SyntaxPolynomial.power p n) (SyntaxPolynomial.power p' n)
  | 0 => .unit
  | 1 => i
  | n+2 => .product (power i (n+1)) i

def symbols (σ : ℕ → C) : (n : ℕ) → ExpressionImage K (SyntaxPolynomial.constructors σ n)
    (SyntaxPolynomial.constructors (fun m => K.obj (σ m)) n)
  | 0 => .product (.coefficient _) (power K .term 0)
  | n+1 => .sum (symbols σ n) (.product (.coefficient _) (power K .term (n+1)))

def terms (V : C) (σ : ℕ → C) (d : ℕ) : ExpressionImage K (SyntaxPolynomial.termExpression V σ d)
    (SyntaxPolynomial.termExpression (K.obj V) (fun n => K.obj (σ n)) d) :=
  .sum (.coefficient _) (symbols K σ d)

def formulas (V : C) (π : ℕ → C) (d : ℕ) : ExpressionImage K (SyntaxPolynomial.formulaExpression V π d)
    (SyntaxPolynomial.formulaExpression (K.obj V) (fun n => K.obj (π n)) d) :=
  .sum (.sum (.sum (.sum (power K .term 2) (symbols K π d)) .formula)
    (power K .formula 2)) (.product (.coefficient _) .formula)

end ExpressionImage
end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
