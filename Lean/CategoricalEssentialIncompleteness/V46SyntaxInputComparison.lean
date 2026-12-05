module

public import CategoricalEssentialIncompleteness.V46NativeSyntaxConstructors
public import CategoricalEssentialIncompleteness.V46SyntaxRuleConstructorSum

/-! # The formula- and term-sort fibers of the complete constructor coproduct

The input at every syntax constructor is its coefficient times an ordered
power of its input sort. Unit isomorphisms remove the terminal factors on
the variable, equality, negation, and implication branches.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (V : D) (σ π : ℕ → D) (Q : Over (sorts D)) {d : ℕ}

abbrev sortPair := (fiber Q .term, fiber Q .formula)

def monomialIso : (t : Constructor d) → inputMonomial V σ π Q t ≅ nativeMonomial V σ π (sortPair Q) t
  | .variable => prod.rightUnitor V
  | .function n => prod.mapIso (Iso.refl _) (termPowerIso (sortPair Q) n)
  | .equality => prod.leftUnitor _
  | .relation n => prod.mapIso (Iso.refl _) (termPowerIso (sortPair Q) n)
  | .negation => prod.leftUnitor _
  | .implication => prod.leftUnitor _
  | .quantification => Iso.refl _

def combinedIso (d : ℕ) : ((rules V σ π d).inference.obj Q).left ≅ allInputs V σ π (sortPair Q) d where
  hom := fromRuleConstructors V σ π Q (fun t => (monomialIso V σ π Q t).hom ≫ nativeConstructor V σ π (sortPair Q) t)
  inv := fromNativeConstructors V σ π (sortPair Q) (fun t => (monomialIso V σ π Q t).inv ≫ ruleConstructor V σ π Q t)
  hom_inv_id := by
    apply ruleConstructor_ext
    intro t
    rw [ruleConstructor_desc_assoc, Category.assoc, nativeConstructor_desc, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply nativeConstructor_ext
    intro t
    rw [nativeConstructor_desc_assoc, Category.assoc, ruleConstructor_desc, Iso.inv_hom_id_assoc, Category.comp_id]

@[reassoc] theorem ruleConstructor_iso (t : Constructor d) :
    ruleConstructor V σ π Q t ≫ (combinedIso V σ π Q d).hom =
      (monomialIso V σ π Q t).hom ≫ nativeConstructor V σ π (sortPair Q) t :=
  ruleConstructor_desc V σ π Q t (fun j => (monomialIso V σ π Q j).hom ≫ nativeConstructor V σ π (sortPair Q) j)

def tag (X : D × D) : X.1 ⨿ X.2 ⟶ sorts D :=
  coprod.desc (terminal.from X.1 ≫ point .term) (terminal.from X.2 ≫ point .formula)

def glue (X : D × D) : Over (sorts D) := Over.mk (tag X)
def syntaxPair (X : D × D) (d : ℕ) := (termInputs V σ X d, formulaInputs V π X d)

theorem nativeConstructor_tag (X : D × D) (t : Constructor d) :
    nativeConstructor V σ π X t ≫ tag (syntaxPair V σ π X d) = terminal.from _ ≫ point t.output := by
  cases t <;> simp only [nativeConstructor, tag, Constructor.output, Category.assoc, coprod.inl_desc, coprod.inr_desc]
  all_goals simp only [← Category.assoc]; exact congrArg (· ≫ _) (terminalIsTerminal.hom_ext _ _)

def overIso (d : ℕ) : (rules V σ π d).inference.obj Q ≅ glue (syntaxPair V σ π (sortPair Q) d) :=
  Over.isoMk (combinedIso V σ π Q d) (by
    apply ruleConstructor_ext
    intro t
    rw [← Category.assoc, ruleConstructor_iso, Category.assoc]
    change (monomialIso V σ π Q t).hom ≫ nativeConstructor V σ π (sortPair Q) t ≫ tag (syntaxPair V σ π (sortPair Q) d) = _
    rw [nativeConstructor_tag, conclusion, ← Category.assoc]
    exact congrArg (· ≫ _) (terminalIsTerminal.hom_ext _ _))

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
