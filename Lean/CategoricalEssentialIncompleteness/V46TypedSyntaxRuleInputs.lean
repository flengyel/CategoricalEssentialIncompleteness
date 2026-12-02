module

public import CategoricalEssentialIncompleteness.V46TwoSortedSyntaxRules
public import CategoricalEssentialIncompleteness.V46SyntacticDerivationPullbackPowers

/-! # Pulling the two-sorted syntax rules back to their typed inputs

The fiber of an ordered power over a constant sort tuple is the corresponding
power of that sort fiber. Distributivity over the coefficient coproduct
gives, at each arity, the monomials of the constructors with that arity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {U : D}

def terminalTuple : (n : ℕ) → ⊤_ D ⟶ finitePower (⊤_ D) n
  | 0 | 1 => 𝟙 _
  | n+2 => prod.lift (terminalTuple (n+1)) (𝟙 _)

omit [FinitaryExtensive D] in
theorem terminalPower_ext (n : ℕ) (x y : U ⟶ finitePower (⊤_ D) n) : x = y := by
  induction n with
  | zero => exact terminalIsTerminal.hom_ext _ _
  | succ n ih =>
    cases n with
    | zero => exact terminalIsTerminal.hom_ext _ _
    | succ n => exact prod.hom_ext (ih _ _) (terminalIsTerminal.hom_ext _ _)

def terminalPowerIso (n : ℕ) : finitePower (⊤_ D) n ≅ ⊤_ D :=
  ⟨terminal.from _, terminalTuple n, terminalPower_ext _ _ _, terminalIsTerminal.hom_ext _ _⟩

theorem constantTuple (b : SortName) (n : ℕ) :
    terminalTuple (D := D) n ≫ finitePowerMap (point b) n = sortTuple b n := by
  induction n with
  | zero => simp [terminalTuple, finitePowerMap, sortTuple]
  | succ n ih =>
    cases n with
    | zero => simp [terminalTuple, finitePowerMap, sortTuple]
    | succ n => simp [terminalTuple, finitePowerMap, sortTuple, prod.lift_map, ih]

abbrev fiberInclusion (Q : Over (sorts D)) (b : SortName) : fiber Q b ⟶ Q.left := pullback.fst Q.hom (point b)

theorem fiberPower (Q : Over (sorts D)) (b : SortName) (n : ℕ) :
    IsPullback (finitePowerMap (fiberInclusion Q b) n) (terminal.from _) (finitePowerMap Q.hom n) (sortTuple b n) := by
  have h := SyntacticDerivation.PullbackPowers.power (IsPullback.of_hasPullback Q.hom (point b)) n
  apply h.of_iso (Iso.refl _) (Iso.refl _) (terminalPowerIso n) (Iso.refl _)
  · simp [fiberInclusion]
  · exact terminalIsTerminal.hom_ext _ _
  · simp
  · rw [Iso.refl_hom, Category.comp_id, ← constantTuple b n, ← Category.assoc]
    change _ = ((terminalPowerIso (D := D) n).hom ≫ (terminalPowerIso n).inv) ≫ _
    rw [Iso.hom_inv_id, Category.id_comp]

variable (V : D) (σ π : ℕ → D) {d : ℕ} (Q : Over (sorts D))

def monomial {n : ℕ} (t : AtArity d n) : D := coefficient V σ π t.1 ⨯ finitePower (fiber Q t.1.input) n

def inputValues {n : ℕ} (t : AtArity d n) : monomial V σ π Q t ⟶ finitePower Q.left n :=
  prod.snd ≫ finitePowerMap (fiberInclusion Q t.1.input) n

theorem constructorSquare {n : ℕ} (t : AtArity d n) :
    IsPullback (prod.fst : monomial V σ π Q t ⟶ coefficient V σ π t.1) (inputValues V σ π Q t)
      (terminal.from _ ≫ sortTuple t.1.input n) (finitePowerMap Q.hom n) := by
  let A := coefficient V σ π t.1
  let X := finitePower (fiber Q t.1.input) n
  have h : IsPullback (prod.fst : A ⨯ X ⟶ A) prod.snd (terminal.from A) (terminal.from X) :=
    IsPullback.of_is_product' (prodIsProd A X) terminalIsTerminal
  exact (h.flip.paste_horiz (fiberPower Q t.1.input n)).flip

theorem aritySquare (i : Fin (max d 2+1)) :
    IsPullback (Sigma.desc (fun t : AtArity d i => (prod.fst : monomial V σ π Q t ⟶ coefficient V σ π t.1) ≫ includeConstructor V σ π t))
      (Sigma.desc (inputValues V σ π Q)) ((rules V σ π d).premises i) (finitePowerMap Q.hom i) :=
  SyntacticDerivation.PullbackPowers.finiteSum
    (fun t : AtArity d i => (prod.fst : monomial V σ π Q t ⟶ coefficient V σ π t.1))
    (inputValues V σ π Q) (fun t : AtArity d i => terminal.from _ ≫ sortTuple t.1.input i)
    (finitePowerMap Q.hom i) (constructorSquare V σ π Q)

def arityIso (i : Fin (max d 2+1)) :
    (∐ fun t : AtArity d i => monomial V σ π Q t) ≅ (rules V σ π d).ruleObject Q i :=
  (aritySquare V σ π Q i).isoPullback

def inputConstructor (i : Fin (max d 2+1)) (t : AtArity d i) :
    monomial V σ π Q t ⟶ (rules V σ π d).ruleObject Q i := Sigma.ι (monomial V σ π Q) t ≫ (arityIso V σ π Q i).hom

theorem inputConstructor_fst (i : Fin (max d 2+1)) (t : AtArity d i) :
    inputConstructor V σ π Q i t ≫ pullback.fst _ _ = prod.fst ≫ includeConstructor V σ π t := by
  rw [inputConstructor, Category.assoc, arityIso, (aritySquare V σ π Q i).isoPullback_hom_fst, Sigma.ι_comp_desc]

theorem inputConstructor_snd (i : Fin (max d 2+1)) (t : AtArity d i) :
    inputConstructor V σ π Q i t ≫ pullback.snd _ _ = inputValues V σ π Q t := by
  rw [inputConstructor, Category.assoc, arityIso, (aritySquare V σ π Q i).isoPullback_hom_snd, Sigma.ι_comp_desc]

theorem inputConstructor_conclusion (i : Fin (max d 2+1)) (t : AtArity d i) :
    inputConstructor V σ π Q i t ≫ (rules V σ π d).ruleConclusion Q i =
    terminal.from _ ≫ point t.1.output := by
  rw [RulePresentation.ruleConclusion, ← Category.assoc, inputConstructor_fst, Category.assoc, constructor_conclusion,
    ← Category.assoc]
  exact congrArg (· ≫ point t.1.output) (terminalIsTerminal.hom_ext _ _)

def inputConstructorsColimit (i : Fin (max d 2+1)) : IsColimit (Cofan.mk _ (inputConstructor V σ π Q i)) :=
  IsColimit.ofIsoColimit (coproductIsCoproduct (fun t : AtArity d i => monomial V σ π Q t))
    (Cocone.ext (arityIso V σ π Q i) (fun _ => rfl))

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
