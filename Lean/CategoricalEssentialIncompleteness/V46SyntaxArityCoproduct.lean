module

public import CategoricalEssentialIncompleteness.V46TypedSyntaxRuleInputs

/-! # The coproduct of the symbol constructors up to a finite arity bound

The syntax polynomial forms its coproduct by adding one arity at a time.
Its inclusions and universal morphism are indexed by each admissible
natural number.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (X : D × D) (σ : ℕ → D)

abbrev termPower (n : ℕ) := (SyntaxPolynomial.power (.term : SyntaxPolynomial D) n).eval.obj X
abbrev symbol (n : ℕ) := σ n ⨯ termPower X n
abbrev symbolSum (d : ℕ) := (SyntaxPolynomial.constructors σ d).eval.obj X

def termPowerIso : (n : ℕ) → finitePower X.1 n ≅ termPower X n
  | 0 | 1 => Iso.refl _
  | n+2 => prod.mapIso (termPowerIso (n+1)) (Iso.refl _)

def includeSymbol (d n : ℕ) (h : n ≤ d) : symbol X σ n ⟶ symbolSum X σ d :=
  match d with
  | 0 => by obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h; exact 𝟙 _
  | k+1 => if he : n ≤ k then includeSymbol k n he ≫ coprod.inl else by
      obtain rfl : n = k+1 := by omega
      exact coprod.inr

theorem includeSymbol_before {d n : ℕ} (h : n ≤ d) :
    includeSymbol X σ (d+1) n (by omega) = includeSymbol X σ d n h ≫ coprod.inl := by
  rw [includeSymbol, dite_eq_left h]

theorem includeSymbol_last (d : ℕ) : includeSymbol X σ (d+1) (d+1) (by omega) = coprod.inr := by
  rw [includeSymbol, dite_eq_right (by omega : ¬d+1 ≤ d)]

variable {Y : D}

def fromSymbols : (d : ℕ) → (∀ n, n ≤ d → (symbol X σ n ⟶ Y)) → (symbolSum X σ d ⟶ Y)
  | 0, f => f 0 (by omega)
  | d+1, f => coprod.desc (fromSymbols d (fun n h => f n (by omega))) (f (d+1) (by omega))

@[reassoc] theorem includeSymbol_fromSymbols (d n : ℕ) (h : n ≤ d) (f : ∀ k, k ≤ d → (symbol X σ k ⟶ Y)) :
    includeSymbol X σ d n h ≫ fromSymbols X σ d f = f n h := by
  induction d with
  | zero => obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h; exact Category.id_comp _
  | succ d ih =>
    by_cases hn : n ≤ d
    · rw [includeSymbol_before X σ hn, Category.assoc, fromSymbols, coprod.inl_desc]
      exact ih hn _
    · obtain rfl : n = d+1 := by omega
      exact (congrArg (· ≫ fromSymbols X σ (d+1) f) (includeSymbol_last X σ d)).trans (coprod.inr_desc _ _)

theorem symbolSum_ext (d : ℕ) (f g : symbolSum X σ d ⟶ Y)
    (h : ∀ n (hn : n ≤ d), includeSymbol X σ d n hn ≫ f = includeSymbol X σ d n hn ≫ g) : f = g := by
  induction d with
  | zero => simpa only [includeSymbol, Category.id_comp] using h 0 (by omega)
  | succ d ih =>
    apply coprod.hom_ext
    · apply ih
      intro n hn
      simpa only [includeSymbol_before X σ hn, Category.assoc] using h n (by omega)
    · exact ((congrArg (· ≫ f) (includeSymbol_last X σ d)).symm.trans (h (d+1) (by omega))).trans
        (congrArg (· ≫ g) (includeSymbol_last X σ d))

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
