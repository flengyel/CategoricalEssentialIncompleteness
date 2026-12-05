module

public import CategoricalEssentialIncompleteness.V46NativeSyntaxConstructors

/-! # The constructor injections commute with morphisms in both syntax sorts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {X Y : D × D} (h : X ⟶ Y)

abbrev termPowerMap (n : ℕ) := (SyntaxPolynomial.power (.term : SyntaxPolynomial D) n).eval.map h

theorem termPowerMap_natural (n : ℕ) :
    finitePowerMap h.1 n ≫ (termPowerIso Y n).hom = (termPowerIso X n).hom ≫ termPowerMap h n := by
  induction n with
  | zero => simp [finitePowerMap, termPowerIso, termPowerMap, SyntaxPolynomial.power, SyntaxPolynomial.eval]
  | succ n ih =>
    cases n with
    | zero => simp [finitePowerMap, termPowerIso, termPowerMap, SyntaxPolynomial.power, SyntaxPolynomial.eval]
    | succ n =>
      change prod.map (finitePowerMap h.1 (n+1)) h.1 ≫ prod.map (termPowerIso Y (n+1)).hom (𝟙 _) =
        prod.map (termPowerIso X (n+1)).hom (𝟙 _) ≫ prod.map (termPowerMap h (n+1)) h.1
      simp only [prod.map_map, ih, Category.comp_id, Category.id_comp]

variable (σ : ℕ → D)
abbrev symbolMap (n : ℕ) : symbol X σ n ⟶ symbol Y σ n := prod.map (𝟙 _) (termPowerMap h n)
abbrev symbolSumMap (d : ℕ) := (SyntaxPolynomial.constructors σ d).eval.map h

@[reassoc] theorem includeSymbol_map (d n : ℕ) (hn : n ≤ d) :
    includeSymbol X σ d n hn ≫ symbolSumMap h σ d = symbolMap h σ n ≫ includeSymbol Y σ d n hn := by
  induction d with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ d ih =>
    by_cases hl : n ≤ d
    · rw [includeSymbol_before X σ hl, includeSymbol_before Y σ hl]
      change (_ ≫ coprod.inl) ≫ coprod.map (symbolSumMap h σ d) (symbolMap h σ (d+1)) = _
      rw [Category.assoc, coprod.inl_map, ← Category.assoc, ih hl, Category.assoc]
      rfl
    · obtain rfl : n = d+1 := by omega
      rw [includeSymbol_last, includeSymbol_last]
      exact coprod.inr_map _ _

variable (V : D) (π : ℕ → D) {d : ℕ}

def nativeMap : (t : Constructor d) → nativeMonomial V σ π X t ⟶ nativeMonomial V σ π Y t
  | .variable => 𝟙 _
  | .function n => symbolMap h σ n
  | .equality => prod.map h.1 h.1
  | .relation n => symbolMap h π n
  | .negation => h.2
  | .implication => prod.map h.2 h.2
  | .quantification => prod.map (𝟙 V) h.2

abbrev allInputMap (d : ℕ) : allInputs V σ π X d ⟶ allInputs V σ π Y d :=
  coprod.map ((SyntaxPolynomial.termExpression V σ d).eval.map h) ((SyntaxPolynomial.formulaExpression V π d).eval.map h)

@[reassoc] theorem nativeConstructor_map (t : Constructor d) :
    nativeConstructor V σ π X t ≫ allInputMap h σ V π d = nativeMap h σ V π t ≫ nativeConstructor V σ π Y t := by
  cases t <;> simp only [nativeConstructor, allInputMap, SyntaxPolynomial.termExpression, SyntaxPolynomial.formulaExpression,
    SyntaxPolynomial.eval, SyntaxPolynomial.sumFunctor, SyntaxPolynomial.productFunctor, SyntaxPolynomial.power,
    nativeMap, Functor.const_obj_map,
    Category.assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp]
  all_goals first | rfl | exact Category.id_comp _ | exact includeSymbol_map_assoc h σ _ _ _ _ | exact includeSymbol_map_assoc h π _ _ _ _

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
