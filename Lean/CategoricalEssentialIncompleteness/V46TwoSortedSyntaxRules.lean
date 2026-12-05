module

public import CategoricalEssentialIncompleteness.V46RuleStackInitiality
public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedFibersSlices
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum

/-! # The finite rule presentation of term and formula syntax

The two judgments are the two coproduct injections of the terminal object.
Each constructor has a coefficient, an output sort, and an ordered power of
one input sort. The nullary tuple is the unique morphism to the terminal
object. The rules are grouped by arity from zero to the maximum of two and
the arity bound of the signature.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules

inductive SortName where
  | term | formula
  deriving DecidableEq, Fintype

/-- Constructor labels for the two polynomials in Definition A.1. -/
inductive Constructor (d : ℕ) where
  | variable | function (n : Fin (d+1))
  | equality | relation (n : Fin (d+1)) | negation | implication | quantification
  deriving DecidableEq, Fintype

namespace Constructor
variable {d : ℕ}

def arity : Constructor d → ℕ
  | .variable => 0
  | .function n | .relation n => n
  | .equality | .implication => 2
  | .negation | .quantification => 1

def output : Constructor d → SortName
  | .variable | .function _ => .term
  | _ => .formula

def input : Constructor d → SortName
  | .negation | .implication | .quantification => .formula
  | _ => .term

theorem arity_le (t : Constructor d) : t.arity ≤ max d 2 := by cases t <;> simp [arity] <;> omega

end Constructor

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

abbrev sorts (D : Type u) [Category.{v} D] [HasTerminal D] [HasBinaryCoproducts D] := (⊤_ D) ⨿ (⊤_ D)

def point : SortName → (⊤_ D ⟶ sorts D)
  | .term => coprod.inl
  | .formula => coprod.inr

def sortTuple (b : SortName) : (n : ℕ) → ⊤_ D ⟶ finitePower (sorts D) n
  | 0 => 𝟙 _
  | 1 => point b
  | n+2 => prod.lift (sortTuple b (n+1)) (point b)

def categoryEquivalence : Over (sorts D) ≌ D × D :=
  (ArithmeticIndexedFibers.coproductSliceEquivalence (⊤_ D) (⊤_ D)).trans
    ((Over.equivalenceOfIsTerminal (Limits.terminalIsTerminal (C := D))).prod
      (Over.equivalenceOfIsTerminal (Limits.terminalIsTerminal (C := D))))

def fiber (Q : Over (sorts D)) (b : SortName) := pullback Q.hom (point b)

def coefficient (V : D) (σ π : ℕ → D) {d : ℕ} : Constructor d → D
  | .variable | .quantification => V
  | .function n => σ n
  | .relation n => π n
  | .equality | .negation | .implication => ⊤_ D

abbrev AtArity (d n : ℕ) := {t : Constructor d // t.arity = n}

def instances (V : D) (σ π : ℕ → D) (d n : ℕ) :=
  ∐ fun t : AtArity d n => coefficient V σ π t.1

def rules (V : D) (σ π : ℕ → D) (d : ℕ) : RulePresentation (sorts D) (max d 2) where
  instances i := instances V σ π d i
  premises i := Sigma.desc (fun t : AtArity d i => terminal.from (coefficient V σ π t.1) ≫ sortTuple t.1.input i)
  conclusion i := Sigma.desc (fun t : AtArity d i => terminal.from (coefficient V σ π t.1) ≫ point t.1.output)

def includeConstructor (V : D) (σ π : ℕ → D) {d n : ℕ} (t : AtArity d n) :
    coefficient V σ π t.1 ⟶ instances V σ π d n := Sigma.ι (fun j : AtArity d n => coefficient V σ π j.1) t

@[simp, reassoc] theorem constructor_premises (V : D) (σ π : ℕ → D) (d : ℕ) (i : Fin (max d 2+1)) (t : AtArity d i) :
    includeConstructor V σ π t ≫ (rules V σ π d).premises i = terminal.from _ ≫ sortTuple t.1.input i :=
  Sigma.ι_comp_desc (fun j : AtArity d i => terminal.from (coefficient V σ π j.1) ≫ sortTuple j.1.input i) t

@[simp, reassoc] theorem constructor_conclusion (V : D) (σ π : ℕ → D) (d : ℕ) (i : Fin (max d 2+1)) (t : AtArity d i) :
    includeConstructor V σ π t ≫ (rules V σ π d).conclusion i = terminal.from _ ≫ point t.1.output :=
  Sigma.ι_comp_desc (fun j : AtArity d i => terminal.from (coefficient V σ π j.1) ≫ point j.1.output) t

def initial (lists : (X : D) → StableListAlgebra X) (V : D) (σ π : ℕ → D) (d : ℕ) :
    IsInitial (RuleStackPaths.algebra lists (rules V σ π d)) := RuleStackPaths.initial lists _

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
