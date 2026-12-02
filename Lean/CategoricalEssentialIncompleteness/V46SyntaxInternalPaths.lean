/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalSyntaxPaths
public import CategoricalEssentialIncompleteness.V46TwoSortedSyntaxInitiality
public import CategoricalEssentialIncompleteness.V46ReadingDerivationPaths

/-! # Comparison of the syntax recodings with the internal paths of Appendix A.1 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) (V : D) (σ π : ℕ → D) (d : ℕ)
local notation "E" => categoryEquivalence (D := D)
local notation "α" => polynomialIso V σ π d
local notation "R" => rules V σ π d
variable (A : Endofunctor.Algebra (polynomial V σ π d)) (I : IsInitial A)

/-- Split the two sorts of an algebra and use the original constructor coefficients. -/
abbrev overSorts := AlgebraTransport.liftedAlgebra (E) (α) A

def overSortsInitial : IsInitial (overSorts V σ π d A) :=
  (AlgebraTransport.initialIff (E) (α) _).symm
    (I.ofIso (AlgebraTransport.mappedLiftIso (E) (α) A).symm)

local notation "B" => overSorts V σ π d A
local notation "J" => overSortsInitial V σ π d A I

/-- The forward map records the ordered children and root rule edge. The
inverse evaluates that path in the given algebra. -/
def internalPathIso : A ≅ syntaxAlgebra lists V σ π d :=
  (AlgebraTransport.mappedLiftIso (E) (α) A).symm ≪≫
    (AlgebraTransport.functor (E) (α)).mapIso (RuleTreePaths.iso lists (R) (B) (J))

/-- For any change of syntax representation, both recordings give the same internal path. -/
theorem internalPathIso_natural (C : Endofunctor.Algebra (polynomial V σ π d))
    (hC : IsInitial C) (f : A ⟶ C) :
    f ≫ (internalPathIso lists V σ π d C hC).hom = (internalPathIso lists V σ π d A I).hom :=
  I.hom_ext _ _

/-- The final edge keeps the particular constructor coefficient and the lower
stack present before its ordered children are traversed. This includes arity zero. -/
theorem internal_constructor {U : D} (c : Constructor d)
    (x : U ⟶ inputMonomial V σ π (B).a c) (s : U ⟶ RuleStackPaths.stack (F := sorts D) lists) :
    let node := x ≫ inputConstructor V σ π (B).a c.index c.inArity
    ∃ h, RuleTreePaths.recordAt lists (R) (B) (J) s (node ≫ RuleStackPaths.operation (R) (B) c.index) =
      InternalGraphPaths.compose _ _ _ _ (RuleTreePaths.childPath lists (R) (B) (J) c.index node s)
        (RuleStackPaths.ruleEdge lists (R) c.index
          (x ≫ prod.fst ≫ includeConstructor V σ π c.inArity) s ≫ InternalGraphPaths.edgePath _ _ _ _) h := by
  dsimp only
  have hc : (x ≫ inputConstructor V σ π (B).a c.index c.inArity) ≫ pullback.fst _ _ =
      x ≫ prod.fst ≫ includeConstructor V σ π c.inArity := by
    rw [Category.assoc, inputConstructor_fst]
    rfl
  simpa only [hc] using RuleTreePaths.recordAt_node lists (R) (B) (J) c.index
    (x ≫ inputConstructor V σ π (B).a c.index c.inArity) s

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding StackEdges
variable {d : ℕ}

/-- The printed tags name the constructor summands of the internal graph. -/
def Constructor.rule : Constructor d → TwoSortedSyntaxRules.Constructor d
  | .variableName => .variable
  | .functionSymbol k => .function k
  | .equality => .equality
  | .relationSymbol k => .relation k
  | .negation => .negation
  | .implication => .implication
  | .quantifier => .quantification

theorem Constructor.rule_arity (c : Constructor d) : c.rule.arity = c.arity := by cases c <;> rfl

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The premise sorts above a lower stack, for each of the fixed finite arities. -/
def premiseSorts (k s : M) : ℕ → M
  | 0 => s
  | n+1 => adjoin k (premiseSorts k s n)

private theorem power_source (n : ℕ) (u s : M) :
    source (SyntaxPolynomial.power .term n) u s = premiseSorts 0 s n := by
  induction n generalizing u s with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [SyntaxPolynomial.power, source, ih, premiseSorts]

private theorem symbol_source (σ : ℕ → Carrier) (d : ℕ) (k : Fin (d+1)) (l s : M) :
    source (SyntaxPolynomial.constructors σ d) (Constructor.arityInput d k ⟪l,0⟫) s =
      premiseSorts 0 s k.val := by
  induction d with
  | zero =>
    obtain rfl := Fin.eq_zero k
    rfl
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [SyntaxPolynomial.constructors, Constructor.arityInput, source, power_source]
    · simp [SyntaxPolynomial.constructors, Constructor.arityInput, source, ih]

/-- Each numeric edge has the source and target of the very same constructor in
the internal graph, including its premise sorts at arity zero and at equality. -/
theorem Constructor.edge_sorts (V : Carrier) (σ π : ℕ → Carrier) (c : Constructor d) (l s : M) :
    nodeSource (termShape V σ d) (formulaShape V π d) (c.polynomialRecord l) s =
        premiseSorts (if c.rule.input = .term then 0 else 1) s c.rule.arity ∧
      target ⟪c.polynomialRecord l,s⟫ = adjoin (if c.rule.output = .term then 0 else 1) s := by
  cases c <;> simp [Constructor.rule, Constructor.polynomialRecord,
    TwoSortedSyntaxRules.Constructor.input, TwoSortedSyntaxRules.Constructor.output,
    TwoSortedSyntaxRules.Constructor.arity, nodeSource, target, termShape, formulaShape,
    SyntaxPolynomial.termExpression, SyntaxPolynomial.formulaExpression, source, symbol_source,
    SyntaxPolynomial.power, premiseSorts]
  case equality => simp [pi₁_zero, pi₂_zero]

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords

namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates TwoSortedSyntaxRules
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] (V : PredicateCategory T) (σ π : ℕ → PredicateCategory T) (d : ℕ)
local notation "L" => ExponentialLists.stableListAlgebra T

omit [𝗣𝗔 ⪯ T] in
theorem final_lower {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (sort : Bool) (p r s : M) (h : PathOfSort d V σ π sort (concat p ⟪r,s⟫)) : s = 0 := by
  simpa [target] using congrArg sndIdx h.2

/-- Recording the printed word directly in the internal graph agrees with
recording its numerical edge path and then passing to the internal graph. -/
theorem internal_path_square :
    (algebraPathIso T V σ π d).hom ≫
      (internalPathIso (L) V σ π d (pathAlgebra T V σ π d) (pathsInitial T V σ π d)).hom =
    (internalPathIso (L) V σ π d (SyntaxLabelRecords.algebra T V σ π d) (SyntaxLabelRecords.initial T V σ π d)).hom :=
  internalPathIso_natural _ _ _ _ _ _ _ _ _ _

def internalPathOver (P : PredicateCategory T) :
    SyntaxPolynomial.algebraWithParameters (SyntaxPolynomial.termExpression V σ d)
      (SyntaxPolynomial.formulaExpression V π d) (SyntaxLabelRecords.algebra T V σ π d) P ≅
    SyntaxPolynomial.algebraWithParameters (SyntaxPolynomial.termExpression V σ d)
      (SyntaxPolynomial.formulaExpression V π d) (syntaxAlgebra (L) V σ π d) P :=
  SyntacticSyntax.parameterAlgebraIso _ _ P ((algebraPathIso T V σ π d) ≪≫
    internalPathIso (L) V σ π d _ (pathsInitial T V σ π d))

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges

namespace CategoricalEssentialIncompleteness.V46.NumericalNamed.SortPaths
open TwoSortedSyntaxRules
variable (V : NumericalTuples.Object) (σ π : ℕ → NumericalTuples.Object) (d : ℕ)
local notation "L" => NumericalStableLists.stableListAlgebra

theorem internal_path_square :
    (algebraIso V σ π d).hom ≫ (internalPathIso (L) V σ π d (algebra V σ π d)
      ((literalWordInitial V σ π d).ofIso (algebraIso V σ π d))).hom =
    (internalPathIso (L) V σ π d (literalWordAlgebra V σ π d) (literalWordInitial V σ π d)).hom :=
  internalPathIso_natural _ _ _ _ _ _ _ _ _ _

def internalPathOver (P : NumericalTuples.Object) :
    SyntaxPolynomial.algebraWithParameters (SyntaxPolynomial.termExpression V σ d)
      (SyntaxPolynomial.formulaExpression V π d) (literalWordAlgebra V σ π d) P ≅
    SyntaxPolynomial.algebraWithParameters (SyntaxPolynomial.termExpression V σ d)
      (SyntaxPolynomial.formulaExpression V π d) (syntaxAlgebra (L) V σ π d) P :=
  SyntacticSyntax.parameterAlgebraIso _ _ P ((algebraIso V σ π d) ≪≫ internalPathIso (L) V σ π d _
    ((literalWordInitial V σ π d).ofIso (algebraIso V σ π d)))

end CategoricalEssentialIncompleteness.V46.NumericalNamed.SortPaths
