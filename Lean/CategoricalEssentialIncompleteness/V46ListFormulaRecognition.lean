module

public import CategoricalEssentialIncompleteness.V46ListsFromSyntax

/-! # Recognition of list formulas in Appendix A.1

Syntax recursion distinguishes letters, encoded lists, and the other formulas.
Remembering the formula on the last summand makes the interpretation of each
constructor commute with the morphism back to formulas.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ListFormulaRecognition
open NullarySyntaxAlgebra
open ListsFromSyntax (cases left_cases left_cases_assoc right_cases right_cases_assoc case_ext)
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

section Cases
variable {A B X Y : D}

def rightCases (f : X ⨯ A ⟶ Y) (g : X ⨯ B ⟶ Y) : X ⨯ (A ⨿ B) ⟶ Y :=
  (prod.braiding _ _).hom ≫ cases ((prod.braiding _ _).hom ≫ f) ((prod.braiding _ _).hom ≫ g)

private theorem right_ext {f g : X ⨯ (A ⨿ B) ⟶ Y}
    (hl : prod.map (𝟙 X) coprod.inl ≫ f = prod.map (𝟙 X) coprod.inl ≫ g)
    (hr : prod.map (𝟙 X) coprod.inr ≫ f = prod.map (𝟙 X) coprod.inr ≫ g) : f = g := by
  apply (cancel_epi (prod.braiding (A ⨿ B) X).hom).mp
  apply case_ext
  · simpa only [braid_natural_assoc] using congrArg ((prod.braiding A X).hom ≫ ·) hl
  · simpa only [braid_natural_assoc] using congrArg ((prod.braiding B X).hom ≫ ·) hr

@[reassoc] private theorem rightCases_left (f : X ⨯ A ⟶ Y) (g : X ⨯ B ⟶ Y) :
    prod.map (𝟙 X) coprod.inl ≫ rightCases f g = f := by
  rw [rightCases, braid_natural_assoc, left_cases]
  exact Iso.hom_inv_id_assoc _ _

@[reassoc] private theorem rightCases_right (f : X ⨯ A ⟶ Y) (g : X ⨯ B ⟶ Y) :
    prod.map (𝟙 X) coprod.inr ≫ rightCases f g = g := by
  rw [rightCases, braid_natural_assoc, right_cases]
  exact Iso.hom_inv_id_assoc _ _

end Cases

variable {V A : D} (S : ListsFromSyntax.AtomSyntax V ((⊤_ D) ⨿ A))

abbrev Formula := S.algebra.a.2
abbrev Word := (ListsFromSyntax.algebra S).carrier
abbrev State := (A ⨿ Formula S) ⨿ Word S

def letter : A ⟶ Formula S := coprod.inr ≫ atomConstructor S.algebra
def empty : ⊤_ D ⟶ Formula S := coprod.inl ≫ atomConstructor S.algebra
def encode : Word S ⟶ Formula S := (ListsFromSyntax.wordEvaluation S).inclusion

def letterState : A ⟶ State S := coprod.inl ≫ coprod.inl
def otherState : Formula S ⟶ State S := coprod.inr ≫ coprod.inl
def wordState : Word S ⟶ State S := coprod.inr

def read : State S ⟶ Formula S :=
  coprod.desc (coprod.desc (letter S) (𝟙 _)) (encode S)

@[simp, reassoc] theorem letter_read : letterState S ≫ read S = letter S := by
  simp [letterState, read]
@[simp, reassoc] theorem other_read : otherState S ≫ read S = 𝟙 _ := by
  simp [otherState, read]
@[simp, reassoc] theorem word_read : wordState S ≫ read S = encode S := coprod.inr_desc _ _

def otherImplication : State S ⨯ State S ⟶ State S :=
  prod.map (read S) (read S) ≫ implicationConstructor S.algebra ≫ otherState S

def letterImplication : A ⨯ State S ⟶ State S :=
  rightCases (prod.map (letterState S) coprod.inl ≫ otherImplication S)
    ((ListsFromSyntax.algebra S).cons ≫ wordState S)

def implication : State S ⨯ State S ⟶ State S :=
  cases (cases (letterImplication S) (prod.map (otherState S) (𝟙 _) ≫ otherImplication S))
    (prod.map (wordState S) (𝟙 _) ≫ otherImplication S)

private theorem implication_read :
    implication S ≫ read S = prod.map (read S) (read S) ≫ implicationConstructor S.algebra := by
  unfold implication
  apply case_ext
  · rw [left_cases_assoc]
    apply case_ext
    · rw [left_cases_assoc]
      unfold letterImplication
      apply right_ext
      · rw [rightCases_left_assoc]
        simp [otherImplication, prod.map_map_assoc, letterState, otherState, read, Category.assoc]
      · rw [rightCases_right_assoc]
        simp only [Category.assoc, word_read, encode, ListsFromSyntax.cons_formula,
          prod.map_map_assoc, Category.id_comp]
        simp [read, letter, encode]
    · rw [right_cases_assoc]
      simp [otherImplication, prod.map_map_assoc, otherState, read, Category.assoc]
  · rw [right_cases_assoc]
    simp [otherImplication, prod.map_map_assoc, otherState, wordState, read, Category.assoc]

def atoms : (⊤_ D) ⨿ A ⟶ State S :=
  coprod.desc ((ListsFromSyntax.algebra S).nil ≫ wordState S) (letterState S)

private theorem atoms_read : atoms S ≫ read S = atomConstructor S.algebra := by
  apply coprod.hom_ext
  · simp only [atoms, coprod.inl_desc_assoc, Category.assoc, word_read,
      encode, ListsFromSyntax.nil_formula]
  · simp [atoms, letter]

/-- The three cases for a formula, with the original term algebra as term sort. -/
def parserAlgebra : Algebra V ((⊤_ D) ⨿ A) where
  a := (S.algebra.a.1, State S)
  str := (S.algebra.str.1, coprod.desc (coprod.desc (coprod.desc (coprod.desc
    (equalityConstructor S.algebra ≫ otherState S) (prod.fst ≫ atoms S))
    (read S ≫ negationConstructor S.algebra ≫ otherState S)) (implication S))
    (prod.map (𝟙 V) (read S) ≫ quantifierConstructor S.algebra ≫ otherState S))

private theorem parse_equality_op :
    equalityConstructor (parserAlgebra S) = equalityConstructor S.algebra ≫ otherState S := by
  simp [equalityConstructor, parserAlgebra, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.constructors, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]
private theorem parse_negation_op : negationConstructor (parserAlgebra S) =
    read S ≫ negationConstructor S.algebra ≫ otherState S := by simp [negationConstructor, parserAlgebra, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.constructors, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]
private theorem parse_implication_op : implicationConstructor (parserAlgebra S) = implication S := by
  simp [implicationConstructor, parserAlgebra, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.constructors, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]
private theorem parse_quantifier_op : quantifierConstructor (parserAlgebra S) =
    prod.map (𝟙 V) (read S) ≫ quantifierConstructor S.algebra ≫ otherState S := by
  simp [quantifierConstructor, parserAlgebra, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.constructors, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]
private theorem parse_atom_op : atomConstructor (parserAlgebra S) = atoms S := by
  simp [atomConstructor, parserAlgebra, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.constructors, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]

def readHom : parserAlgebra S ⟶ S.algebra :=
  homOfConstructors (𝟙 S.algebra.a.1, read S)
    (by
      change variableConstructor S.algebra ≫ 𝟙 _ = variableConstructor S.algebra
      exact Category.comp_id _)
    (by
      rw [parse_equality_op, Category.assoc, other_read, Category.comp_id]
      change _ = prod.map (𝟙 S.algebra.a.1) (𝟙 S.algebra.a.1) ≫ equalityConstructor S.algebra
      rw [prod.map_id_id, Category.id_comp])
    (by simp [parse_atom_op, atoms_read])
    (by simp [parse_negation_op]) (by simp [parse_implication_op, implication_read])
    (by simp [parse_quantifier_op])

/-- The syntax fold which records the three cases. -/
def parse : Formula S ⟶ State S := (S.initial.to (parserAlgebra S)).f.2

@[simp, reassoc] theorem parse_read : parse S ≫ read S = 𝟙 (Formula S) := by
  exact congrArg (fun (f : S.algebra ⟶ S.algebra) => f.f.2)
    (S.initial.hom_ext (S.initial.to (parserAlgebra S) ≫ readHom S) (𝟙 _))

@[reassoc] theorem atom_parse : atomConstructor S.algebra ≫ parse S = atoms S :=
  (hom_atom (S.initial.to (parserAlgebra S))).trans (parse_atom_op S)

@[simp, reassoc] theorem letter_parse : letter S ≫ parse S = letterState S := by
  simp [letter, atom_parse, atoms]

@[simp, reassoc] theorem empty_parse :
    empty S ≫ parse S = (ListsFromSyntax.algebra S).nil ≫ wordState S := by
  simp [empty, atom_parse, atoms]

@[reassoc] theorem implication_parse : implicationConstructor S.algebra ≫ parse S =
    prod.map (parse S) (parse S) ≫ implication S :=
  (hom_implication (S.initial.to (parserAlgebra S))).trans (by rw [parse_implication_op]; rfl)

theorem implication_letter : prod.map (letterState S) (𝟙 _) ≫ implication S = letterImplication S := by
  dsimp only [letterState, implication]
  rw [show prod.map (coprod.inl ≫ coprod.inl) (𝟙 (State S)) =
    prod.map coprod.inl (𝟙 _) ≫ prod.map coprod.inl (𝟙 _) by simp [prod.map_map]]
  rw [Category.assoc, left_cases, left_cases]

@[reassoc] theorem implication_word :
    prod.map (letterState S) (wordState S) ≫ implication S =
      (ListsFromSyntax.algebra S).cons ≫ wordState S := by
  rw [show prod.map (letterState S) (wordState S) =
      prod.map (𝟙 A) (wordState S) ≫ prod.map (letterState S) (𝟙 _) by simp [prod.map_map]]
  rw [Category.assoc, implication_letter]
  exact rightCases_right _ _

theorem encode_parse : encode S ≫ parse S = wordState S := by
  let L := ListsFromSyntax.algebra S
  let B : ListAlgebra A := ⟨State S, L.nil ≫ wordState S, prod.map (letterState S) (𝟙 _) ≫ implication S⟩
  have h₁ : encode S ≫ parse S = L.fold (ListsFromSyntax.isInitial S) B := by
    apply L.fold_unique (ListsFromSyntax.isInitial S) B
    · change (ListsFromSyntax.algebra S).nil ≫ (ListsFromSyntax.wordEvaluation S).inclusion ≫ parse S = _
      rw [← Category.assoc, ListsFromSyntax.nil_formula]
      exact empty_parse S
    · change (ListsFromSyntax.algebra S).cons ≫ (ListsFromSyntax.wordEvaluation S).inclusion ≫ parse S = _
      rw [← Category.assoc, ListsFromSyntax.cons_formula, Category.assoc, implication_parse]
      simp only [prod.map_map_assoc, Category.comp_id, Category.id_comp, B]
      change prod.map (letter S ≫ parse S) _ ≫ _ = _
      rw [letter_parse]
      rfl
  have h₂ : wordState S = L.fold (ListsFromSyntax.isInitial S) B := by
    apply L.fold_unique (ListsFromSyntax.isInitial S) B
    · rfl
    · dsimp only [B]
      rw [prod.map_map_assoc, Category.id_comp, Category.comp_id, implication_word]
  exact h₁.trans h₂.symm

/-- The letter tag in the first component of the recognition fold. -/
def tag : State S ⟶ (⊤_ D) ⨿ A :=
  coprod.desc (coprod.desc coprod.inr (terminal.from _ ≫ coprod.inl))
    (terminal.from _ ≫ coprod.inl)

/-- The true summand consists of encoded lists. -/
def valid : State S ⟶ Two D := coprod.map (terminal.from _) (terminal.from _)

def alpha : Formula S ⟶ (⊤_ D) ⨿ A := parse S ≫ tag S
def beta : Formula S ⟶ Two D := parse S ≫ valid S

@[simp, reassoc] theorem letter_alpha : letter S ≫ alpha S = coprod.inr := by
  rw [alpha, ← Category.assoc, letter_parse]
  simp [tag, letterState]
@[simp, reassoc] theorem empty_alpha :
    empty S ≫ alpha S = terminal.from _ ≫ coprod.inl := by
  rw [alpha, ← Category.assoc, empty_parse]
  simp [tag, wordState]
@[simp, reassoc] theorem letter_beta : letter S ≫ beta S = Two.constant A false := by
  rw [beta, ← Category.assoc, letter_parse]
  simp [valid, letterState, Two.constant, Two.point]
@[simp, reassoc] theorem empty_beta : empty S ≫ beta S = Two.constant (⊤_ D) true := by
  rw [beta, ← Category.assoc, empty_parse]
  simp [valid, wordState, Two.constant, Two.point]
@[simp, reassoc] theorem encode_beta : encode S ≫ beta S = Two.constant (Word S) true := by
  rw [beta, ← Category.assoc, encode_parse]
  simp [valid, wordState, Two.constant, Two.point]

private theorem wordState_pullback :
    IsPullback (wordState S) (terminal.from _) (valid S) (Two.point true) := by
  let h := (BinaryCofan.isVanKampen_iff _).mp
    (FinitaryExtensive.vanKampen _ (coprodIsCoprod (⊤_ D) (⊤_ D)))
    (BinaryCofan.mk (coprod.inl : A ⨿ Formula S ⟶ State S) (wordState S))
  exact ((h (terminal.from _) (terminal.from _) (valid S)
    (by simp [valid]) (by simp [wordState, valid])).mp ⟨coprodIsCoprod _ _⟩).2

/-- The formulas fixed by normalization are exactly the true fiber of recognition. -/
theorem trueFiber : IsPullback (encode S) (terminal.from _) (beta S) (Two.point true) := by
  refine IsPullback.mk' (encode_beta S) ?_ ?_
  · intro X a b hab _
    change a ≫ equalizer.ι _ _ = b ≫ equalizer.ι _ _ at hab
    exact (cancel_mono _).mp hab
  · intro X a b hab
    let h := wordState_pullback S
    have he : (a ≫ parse S) ≫ valid S = b ≫ Two.point true := (Category.assoc _ _ _).trans hab
    refine ⟨h.lift (a ≫ parse S) b he, ?_, h.lift_snd _ _ _⟩
    rw [← word_read, h.lift_fst_assoc, Category.assoc, parse_read, Category.comp_id]

/-- The constructor inclusion identifies the list carrier with the chosen true fiber. -/
def trueFiberIso : Word S ≅ Two.Fiber (beta S) true :=
  (trueFiber S).isoPullback ≪≫ (PresentationLemmas.bound_isPullback (beta S) (Two.point true)).isoPullback.symm

/-- The letter atom is precisely the fiber of the right injection along the letter tag. -/
theorem letterFiber : IsPullback (letter S) (𝟙 A) (alpha S) coprod.inr := by
  let nonletter : (Formula S ⨿ Word S) ⟶ State S := coprod.desc (otherState S) (wordState S)
  have hc : IsColimit (BinaryCofan.mk nonletter (letterState S)) :=
    BinaryCofan.isColimitMk
      (fun c => coprod.desc (coprod.desc c.inr (coprod.inl ≫ c.inl)) (coprod.inr ≫ c.inl))
      (by intro c; apply coprod.hom_ext <;> simp [nonletter, otherState, wordState])
      (by intro c; simp [letterState])
      (by
        intro c g h₀ h₁
        apply coprod.hom_ext
        · apply coprod.hom_ext
          · simpa [letterState, Category.assoc] using h₁
          · simpa [nonletter, otherState, Category.assoc] using congrArg (coprod.inl ≫ ·) h₀
        · simpa [nonletter, wordState, Category.assoc] using congrArg (coprod.inr ≫ ·) h₀)
  have h : IsPullback (letterState S) (𝟙 A) (tag S) coprod.inr := by
    let hv := (BinaryCofan.isVanKampen_iff _).mp
      (FinitaryExtensive.vanKampen _ (coprodIsCoprod (⊤_ D) A))
      (BinaryCofan.mk nonletter (letterState S))
    exact ((hv (terminal.from _) (𝟙 A) (tag S)
      (by apply coprod.hom_ext <;> simp [tag, nonletter, otherState, wordState])
      (by simp [tag, letterState])).mp ⟨hc⟩).2
  refine IsPullback.mk' (by simp [letter_alpha]) (fun _ _ _ _ h => by simpa using h) ?_
  intro U f a he
  have ha : (f ≫ parse S) ≫ tag S = a ≫ coprod.inr := (Category.assoc _ _ _).trans he
  refine ⟨a, ?_, Category.comp_id _⟩
  have w := h.lift_fst (f ≫ parse S) a ha
  rw [show h.lift _ _ ha = a by simpa using h.lift_snd _ _ ha] at w
  simpa [Category.assoc] using congrArg (· ≫ read S) w

/-- The variable constructor identifies the term sort with the variable object. -/
def variableIso : V ≅ S.algebra.a.1 :=
  letI : IsIso S.algebra.str := Endofunctor.Algebra.Initial.str_isIso S.initial
  letI : IsIso S.algebra.str.1 := by
    change IsIso ((CategoryTheory.Prod.fst D D).map S.algebra.str)
    infer_instance
  NullaryInterpretation.variableInputIso V ≪≫ asIso S.algebra.str.1

@[simp] theorem variableIso_hom : (variableIso S).hom = variableConstructor S.algebra := rfl

theorem parser_term : (S.initial.to (parserAlgebra S)).f.1 = 𝟙 _ := by
  have h := congrArg (fun (f : S.algebra ⟶ S.algebra) => f.f.1)
    (S.initial.hom_ext (S.initial.to (parserAlgebra S) ≫ readHom S) (𝟙 _))
  change (S.initial.to (parserAlgebra S)).f.1 ≫ 𝟙 _ = 𝟙 _ at h
  simpa using h

@[reassoc] theorem equality_parse : equalityConstructor S.algebra ≫ parse S =
    equalityConstructor S.algebra ≫ otherState S := by
  rw [show equalityConstructor S.algebra ≫ parse S = _ from hom_equality (S.initial.to (parserAlgebra S)),
    parser_term, prod.map_id_id, Category.id_comp, parse_equality_op]

@[reassoc] theorem negation_parse : negationConstructor S.algebra ≫ parse S =
    negationConstructor S.algebra ≫ otherState S := by
  rw [show negationConstructor S.algebra ≫ parse S = _ from hom_negation (S.initial.to (parserAlgebra S)),
    parse_negation_op, ← Category.assoc]
  change (parse S ≫ read S) ≫ _ = _
  rw [parse_read, Category.id_comp]

@[reassoc] theorem quantifier_parse : quantifierConstructor S.algebra ≫ parse S =
    quantifierConstructor S.algebra ≫ otherState S := by
  rw [show quantifierConstructor S.algebra ≫ parse S = _ from hom_quantifier (S.initial.to (parserAlgebra S)),
    parse_quantifier_op, prod.map_map_assoc]
  change prod.map (𝟙 V ≫ 𝟙 V) (parse S ≫ read S) ≫ _ = _
  rw [Category.id_comp, parse_read, prod.map_id_id, Category.id_comp]

@[simp, reassoc] theorem other_tag : otherState S ≫ tag S = terminal.from _ ≫ coprod.inl := by
  simp [otherState, tag]
@[simp, reassoc] theorem other_valid : otherState S ≫ valid S = Two.constant _ false := by
  simp [otherState, valid, Two.constant, Two.point]
@[simp, reassoc] theorem word_tag : wordState S ≫ tag S = terminal.from _ ≫ coprod.inl := by
  simp [wordState, tag]
@[simp, reassoc] theorem word_valid : wordState S ≫ valid S = Two.constant _ true := by
  simp [wordState, valid, Two.constant, Two.point]

theorem equality_alpha : equalityConstructor S.algebra ≫ alpha S = terminal.from _ ≫ coprod.inl := by
  rw [alpha, equality_parse_assoc, other_tag]
  simp
theorem equality_beta : equalityConstructor S.algebra ≫ beta S = Two.constant _ false := by
  rw [beta, equality_parse_assoc, other_valid, Two.comp_constant]
theorem negation_alpha : negationConstructor S.algebra ≫ alpha S = terminal.from _ ≫ coprod.inl := by
  rw [alpha, negation_parse_assoc, other_tag]
  simp
theorem negation_beta : negationConstructor S.algebra ≫ beta S = Two.constant _ false := by
  rw [beta, negation_parse_assoc, other_valid, Two.comp_constant]
theorem quantifier_alpha : quantifierConstructor S.algebra ≫ alpha S = terminal.from _ ≫ coprod.inl := by
  rw [alpha, quantifier_parse_assoc, other_tag]
  simp
theorem quantifier_beta : quantifierConstructor S.algebra ≫ beta S = Two.constant _ false := by
  rw [beta, quantifier_parse_assoc, other_valid, Two.comp_constant]

/-- The characteristic morphism of the letter summand in the tag object. -/
def letterTest (A : D) : (⊤_ D) ⨿ A ⟶ Two D :=
  coprod.desc (Two.point false) (Two.constant A true)

private theorem and_false {U : D} (p : U ⟶ Two D) :
    Two.binary Bool.and (Two.constant U false) p = Two.constant U false := bot_inf_eq _
private theorem and_true {U : D} (p : U ⟶ Two D) :
    Two.binary Bool.and (Two.constant U true) p = p := top_inf_eq _

private theorem implication_tag : implication S ≫ tag S = terminal.from _ ≫ coprod.inl := by
  unfold implication
  apply case_ext
  · rw [left_cases_assoc]
    apply case_ext
    · rw [left_cases_assoc]
      unfold letterImplication
      apply right_ext
      · rw [rightCases_left_assoc]
        simp [otherImplication]
      · rw [rightCases_right_assoc]
        simp
    · rw [right_cases_assoc]
      simp [otherImplication]
  · rw [right_cases_assoc]
    simp [otherImplication]

private theorem implication_valid : implication S ≫ valid S =
    Two.binary Bool.and (prod.fst ≫ tag S ≫ letterTest A) (prod.snd ≫ valid S) := by
  unfold implication
  apply case_ext
  · rw [left_cases_assoc]
    apply case_ext
    · rw [left_cases_assoc]
      unfold letterImplication
      apply right_ext
      · rw [rightCases_left_assoc]
        simp [otherImplication, tag, letterTest, valid, otherState]
        exact (Two.binary_constant _ Bool.and true false).symm
      · rw [rightCases_right_assoc]
        simp [tag, letterTest, valid, wordState]
        exact (Two.binary_constant _ Bool.and true true).symm
    · rw [right_cases_assoc]
      simp [otherImplication, tag, letterTest]
      exact (and_false _).symm
  · rw [right_cases_assoc]
    simp [otherImplication, tag, letterTest]
    exact (and_false _).symm

theorem implication_alpha : implicationConstructor S.algebra ≫ alpha S = terminal.from _ ≫ coprod.inl := by
  rw [alpha, implication_parse_assoc, implication_tag]
  simp

theorem implication_beta : implicationConstructor S.algebra ≫ beta S =
    Two.binary Bool.and (prod.fst ≫ alpha S ≫ letterTest A) (prod.snd ≫ beta S) := by
  rw [beta, implication_parse_assoc, implication_valid, Two.comp_binary]
  simp [alpha]

private theorem letterTest_pullback : IsPullback (coprod.inr : A ⟶ (⊤_ D) ⨿ A)
    (terminal.from A) (letterTest A) (Two.point true) := by
  let h := (BinaryCofan.isVanKampen_iff _).mp
    (FinitaryExtensive.vanKampen _ (coprodIsCoprod (⊤_ D) (⊤_ D)))
    (BinaryCofan.mk (coprod.inl : ⊤_ D ⟶ (⊤_ D) ⨿ A) coprod.inr)
  exact ((h (𝟙 _) (terminal.from _) (letterTest A) (by simp [letterTest, Two.point])
    (by simp [letterTest, Two.constant, Two.point])).mp ⟨coprodIsCoprod _ _⟩).2

/-- The inverse image of the list formulas along implication consists of a letter and an encoded list. -/
theorem implicationFiber :
    IsPullback (prod.map (letter S) (encode S)) (ListsFromSyntax.algebra S).cons
      (implicationConstructor S.algebra) (encode S) := by
  have monoEncode {U : D} (a b : U ⟶ Word S) (h : a ≫ encode S = b ≫ encode S) : a = b :=
    (cancel_mono (equalizer.ι _ _)).mp h
  have monoLetter {U : D} (a b : U ⟶ A) (h : a ≫ letter S = b ≫ letter S) : a = b := by
    have hh := congrArg (· ≫ alpha S) h
    simp only [Category.assoc, letter_alpha] at hh
    exact (cancel_mono (coprod.inr : A ⟶ (⊤_ D) ⨿ A)).mp hh
  have operation : prod.map (letter S) (encode S) ≫ implicationConstructor S.algebra =
      (ListsFromSyntax.algebra S).cons ≫ encode S := (ListsFromSyntax.cons_formula S).symm
  refine IsPullback.mk' operation ?_ ?_
  · intro U a b h _
    apply prod.hom_ext
    · apply monoLetter
      simpa only [Category.assoc, prod.map_fst] using congrArg (· ≫ prod.fst) h
    · apply monoEncode
      simpa only [Category.assoc, prod.map_snd] using congrArg (· ≫ prod.snd) h
  · intro U f w hw
    have hr := congrArg (· ≫ beta S) hw
    simp only [Category.assoc, implication_beta, Two.comp_binary, encode_beta, Two.comp_constant] at hr
    change (f ≫ prod.fst ≫ alpha S ≫ letterTest A) ⊓ (f ≫ prod.snd ≫ beta S) = ⊤ at hr
    obtain ⟨hal, hbe⟩ := inf_eq_top_iff.mp hr
    let tagValue := (letterTest_pullback (A := A)).lift ((f ≫ prod.fst) ≫ alpha S)
      (terminal.from U) (by simpa only [Category.assoc, Two.top_def, Two.constant] using hal)
    have htag : tagValue ≫ coprod.inr = (f ≫ prod.fst) ≫ alpha S :=
      IsPullback.lift_fst _ _ _ _
    let a := (letterFiber S).lift (f ≫ prod.fst) tagValue htag.symm
    let v := (trueFiber S).lift (f ≫ prod.snd) (terminal.from U) (by
      simpa only [Category.assoc, Two.top_def, Two.constant] using hbe)
    have hh : prod.lift a v ≫ prod.map (letter S) (encode S) = f := by
      apply prod.hom_ext <;> simp [a, v]
    refine ⟨prod.lift a v, hh, monoEncode _ _ ?_⟩
    rw [Category.assoc, ← operation, ← Category.assoc, hh, hw]

/-- Extend a value on encoded lists by the empty-list value on every other formula. -/
def extend {Z : D} (z : ⊤_ D ⟶ Z) (h : Word S ⟶ Z) : Formula S ⟶ Z :=
  parse S ≫ coprod.desc (terminal.from _ ≫ z) h

@[simp, reassoc] theorem encode_extend {Z : D} (z : ⊤_ D ⟶ Z) (h : Word S ⟶ Z) :
    encode S ≫ extend S z h = h := by
  rw [extend, ← Category.assoc, encode_parse]
  exact coprod.inr_desc _ _

theorem extend_false {Z U : D} (z : ⊤_ D ⟶ Z) (h : Word S ⟶ Z)
    (f : U ⟶ Formula S) (hf : f ≫ beta S = Two.constant U false) :
    f ≫ extend S z h = terminal.from U ≫ z := by
  have hpb : IsPullback (coprod.inl : A ⨿ Formula S ⟶ State S) (terminal.from _)
      (valid S) (Two.point false) := by
    let h := (BinaryCofan.isVanKampen_iff _).mp
      (FinitaryExtensive.vanKampen _ (coprodIsCoprod (⊤_ D) (⊤_ D)))
      (BinaryCofan.mk (coprod.inl : A ⨿ Formula S ⟶ State S) (wordState S))
    exact ((h (terminal.from _) (terminal.from _) (valid S)
      (by simp [valid]) (by simp [wordState, valid])).mp ⟨coprodIsCoprod _ _⟩).1
  let k := hpb.lift (f ≫ parse S) (terminal.from _) ((Category.assoc _ _ _).trans hf)
  have q : k ≫ coprod.inl = f ≫ parse S := hpb.lift_fst _ _ _
  rw [extend, ← Category.assoc, ← q]
  simp

/-- The third component of the fold for the list algebra with carrier `B.carrier`. -/
def evaluate (B : ListAlgebra A) : Formula S ⟶ B.carrier :=
  extend S B.nil ((ListsFromSyntax.algebra S).fold (ListsFromSyntax.isInitial S) B)

theorem evaluate_empty (B : ListAlgebra A) : empty S ≫ evaluate S B = B.nil := by
  rw [← show (ListsFromSyntax.algebra S).nil ≫ encode S = empty S from ListsFromSyntax.nil_formula S,
    Category.assoc, evaluate, encode_extend, ListAlgebra.fold_nil]

theorem evaluate_cons (B : ListAlgebra A) :
    prod.map (letter S) (encode S) ≫ implicationConstructor S.algebra ≫ evaluate S B =
      prod.map (𝟙 A) (encode S ≫ evaluate S B) ≫ B.cons := by
  rw [← Category.assoc, ← show (ListsFromSyntax.algebra S).cons ≫ encode S = prod.map (letter S) (encode S) ≫ implicationConstructor S.algebra from ListsFromSyntax.cons_formula S,
    Category.assoc, evaluate, encode_extend, ListAlgebra.fold_cons]

theorem extend_unique (B : ListAlgebra A) (h : Word S ⟶ B.carrier)
    (hz : (ListsFromSyntax.algebra S).nil ≫ h = B.nil)
    (hc : (ListsFromSyntax.algebra S).cons ≫ h = prod.map (𝟙 A) h ≫ B.cons) :
    extend S B.nil h = evaluate S B := by
  rw [(ListsFromSyntax.algebra S).fold_unique (ListsFromSyntax.isInitial S) B h hz hc]
  rfl

end CategoricalEssentialIncompleteness.V46.ListFormulaRecognition
