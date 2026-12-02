module

public import CategoricalEssentialIncompleteness.V46TypedSyntaxRuleInputs

/-! # The constructor coproduct of the two-sorted inference functor -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (V : D) (σ π : ℕ → D) {d : ℕ} (Q : Over (sorts D)) {Y : D}

def Constructor.index (t : Constructor d) : Fin (max d 2+1) := ⟨t.arity, by have := t.arity_le; omega⟩
def Constructor.inArity (t : Constructor d) : AtArity d t.index := ⟨t, rfl⟩

abbrev inputMonomial (t : Constructor d) := coefficient V σ π t ⨯ finitePower (fiber Q t.input) t.arity

def inputAtArityIso {n : ℕ} (t : AtArity d n) : monomial V σ π Q t ≅ inputMonomial V σ π Q t.1 := by
  obtain ⟨t, h⟩ := t
  subst n
  exact Iso.refl _

def ruleConstructor (t : Constructor d) : inputMonomial V σ π Q t ⟶ ((rules V σ π d).inference.obj Q).left :=
  inputConstructor V σ π Q t.index t.inArity ≫ Sigma.ι ((rules V σ π d).ruleObject Q) t.index

theorem inputAtArity_constructor (i : Fin (max d 2+1)) (t : AtArity d i) :
    (inputAtArityIso V σ π Q t).hom ≫ ruleConstructor V σ π Q t.1 =
      inputConstructor V σ π Q i t ≫ Sigma.ι ((rules V σ π d).ruleObject Q) i := by
  obtain ⟨n, hi⟩ := i
  obtain ⟨t,h⟩ := t
  change t.arity = n at h
  subst n
  exact Category.id_comp _

def fromRuleConstructors (f : ∀ t : Constructor d, inputMonomial V σ π Q t ⟶ Y) :
    ((rules V σ π d).inference.obj Q).left ⟶ Y :=
  Sigma.desc (fun i => (arityIso V σ π Q i).inv ≫ Sigma.desc
    (fun t : AtArity d i => (inputAtArityIso V σ π Q t).hom ≫ f t.1))

@[reassoc] theorem ruleConstructor_desc (t : Constructor d) (f : ∀ k : Constructor d, inputMonomial V σ π Q k ⟶ Y) :
    ruleConstructor V σ π Q t ≫ fromRuleConstructors V σ π Q f = f t := by
  simp only [ruleConstructor, fromRuleConstructors, inputConstructor, Category.assoc, Sigma.ι_comp_desc, Iso.hom_inv_id_assoc]
  exact Category.id_comp _

theorem ruleConstructor_ext (f g : ((rules V σ π d).inference.obj Q).left ⟶ Y)
    (h : ∀ t : Constructor d, ruleConstructor V σ π Q t ≫ f = ruleConstructor V σ π Q t ≫ g) : f = g := by
  apply Sigma.hom_ext
  intro i
  apply Cofan.IsColimit.hom_ext (inputConstructorsColimit V σ π Q i)
  intro t
  have he := congrArg ((inputAtArityIso V σ π Q t).hom ≫ ·) (h t.1)
  rw [← Category.assoc, inputAtArity_constructor, Category.assoc, ← Category.assoc (inputAtArityIso V σ π Q t).hom,
    inputAtArity_constructor, Category.assoc] at he
  exact he

theorem conclusion (t : Constructor d) : ruleConstructor V σ π Q t ≫ ((rules V σ π d).inference.obj Q).hom =
    terminal.from _ ≫ point t.output := by
  rw [ruleConstructor, Category.assoc]
  change inputConstructor V σ π Q t.index t.inArity ≫ Sigma.ι _ _ ≫ Sigma.desc _ = _
  rw [Sigma.ι_comp_desc, inputConstructor_conclusion]
  rfl

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
