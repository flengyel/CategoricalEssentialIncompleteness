/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneGuardSignaturePA
public import CategoricalEssentialIncompleteness.V46KleeneRightWitnessEquationsPA

/-! # Satisfaction of the two equational witness-gate axioms

The variables occurring only on the right side of the principal equation
are assigned arbitrary model values. The two actual appended program
equations hold in the total history interpretation for each default. The
helper system's equations form the remaining system-specific assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
namespace GuardInterpretation
open FiniteSignature FunctionTerms KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance gateAxiomISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def vector (xs : List M) : M := xs.foldl concat 0

private theorem vector_snoc (xs : List M) (x : M) :
    vector (xs++[x])=concat (vector xs) x := by simp [vector]

theorem slots_for_application (S : List (Meaning M)) (s f : M) (hf : letter 29 f)
    (args : List M) (ht : ∀ t∈args, term t) :
    slots args.length (operandValues (interpretation S).value s (app f args)) =
    vector (args.map ((interpretation S).value s)) := by
  let V := (interpretation S).value s
  let A := operandValues (interpretation S).value s (app f args)
  have hget (j : ℕ) (hj : j<args.length) : A (↑(j+1:ℕ))=V args[j] := by
    have hlt : (↑(j+1:ℕ):M)<length (app f args) := by
      rw [app_length hf _ ht]
      exact_mod_cast Nat.succ_lt_succ hj
    have hp : (↑(j+1:ℕ):M)≠0 := by exact_mod_cast Nat.succ_ne_zero j
    simp only [A,operandValues,ite_eq_left (And.intro hp hlt),app_argument hf args ht j hj,V]
  have hpre (n : ℕ) : n≤args.length → slots n A=vector ((args.take n).map V) := by
    induction n with
    | zero => simp [slots,vector]
    | succ n ih =>
      intro hn
      have hj : n<args.length := hn
      rw [slots,ih hj.le,hget n hj,List.take_succ_eq_append_getElem hj,List.map_append]
      exact (vector_snoc _ _).symm
  simpa [A,V] using hpre args.length (le_refl _)

theorem value_at_letter (S : List (Meaning M)) (s f : M) (hf : letter 29 f)
    (args : List M) (ht : ∀ t∈args, term t) (F : M → M)
    (hselect : ∀ a : M → M, dispatch S f (↑(args.length+1 : ℕ)) a=F (slots args.length a)) :
    (interpretation S).value s (app f args) = F (vector (args.map ((interpretation S).value s))) := by
  have hfields := app_fields hf args ht
  have hh := app_head hf args ht
  have hhead : letter 29 (coordinate 0 (app f args)) := by rwa [hh]
  have h := application_value S s (app f args) hfields.2.1 hfields.1 hhead
  rw [hh,app_length hf _ ht,hselect,slots_for_application S s f hf args ht] at h
  exact h

/-- The new principal, guard and checker meanings take precedence on their
respective arities. The remaining meanings are those of the helper system. -/
def signature (p g c : ℕ) (d : M) (helpers : List (Meaning M)) : List (Meaning M) :=
  principal (functionLetter p) d :: guard (functionLetter g) d :: check (functionLetter c) :: helpers

private theorem select_principal (p g c : ℕ) (d : M) (helpers : List (Meaning M)) (a : M → M) :
    dispatch (signature p g c d helpers) (functionLetter p : M) 3 a =
      (principal (functionLetter p) d).apply (slots 2 a) := by
  change (if (functionLetter p : M)=(functionLetter p : M) ∧ (3:M)=((2+1:ℕ):M)
    then _ else _) = _
  rw [ite_eq_left (by norm_num)]
  rfl

private theorem select_guard (p g c : ℕ) (d : M) (helpers : List (Meaning M)) (a : M → M) :
    dispatch (signature p g c d helpers) (functionLetter g : M) 5 a =
      (guard (functionLetter g) d).apply (slots 4 a) := by
  change (if (functionLetter g : M)=(functionLetter p : M) ∧ (5:M)=((2+1:ℕ):M) then _ else
    if (functionLetter g : M)=(functionLetter g : M) ∧ (5:M)=((4+1:ℕ):M) then _ else _) = _
  rw [ite_eq_right (by norm_num),ite_eq_left (by norm_num)]
  rfl

private theorem select_check (p g c : ℕ) (hgc : g≠c) (d : M) (helpers : List (Meaning M)) (a : M → M) :
    dispatch (signature p g c d helpers) (functionLetter c : M) 5 a =
      (check (M := M) (functionLetter c)).apply (slots 4 a) := by
  have hletter : (functionLetter c : M)≠(functionLetter g : M) := by
    intro he
    have hN : functionLetter c=functionLetter g := by exact_mod_cast he
    exact hgc ((indexedSymbol_increasing 29 27).injective hN).symm
  change (if (functionLetter c : M)=(functionLetter p : M) ∧ (5:M)=((2+1:ℕ):M) then _ else
    if (functionLetter c : M)=(functionLetter g : M) ∧ (5:M)=((4+1:ℕ):M) then _ else
    if (functionLetter c : M)=(functionLetter c : M) ∧ (5:M)=((4+1:ℕ):M) then _ else _) = _
  rw [ite_eq_right (by norm_num),ite_eq_right (fun h => hletter h.1),ite_eq_left (by norm_num)]
  rfl

private theorem value_two (S : List (Meaning M)) (s f i x : M) (hf : letter 29 f)
    (hi : term i) (hx : term x) (F : M → M)
    (hselect : ∀ a : M → M, dispatch S f 3 a=F (slots 2 a)) :
    (interpretation S).value s (app f [i,x]) =
      F (?[(interpretation S).value s i,(interpretation S).value s x]) := by
  have h := value_at_letter S s f hf [i,x] (by simp [hi,hx]) F (by simpa using hselect)
  have packTwo (v : M → M) : vector ([i,x].map v) = ?[v i,v x] := by simp [vector]
  exact h.trans (congrArg F (packTwo _))

private theorem value_four (S : List (Meaning M)) (s f i x u y : M) (hf : letter 29 f)
    (hi : term i) (hx : term x) (hu : term u) (hy : term y) (F : M → M)
    (hselect : ∀ a : M → M, dispatch S f 5 a=F (slots 4 a)) :
    (interpretation S).value s (app f [i,x,u,y]) =
      F (?[(interpretation S).value s i,(interpretation S).value s x,
          (interpretation S).value s u,(interpretation S).value s y]) := by
  have h := value_at_letter S s f hf [i,x,u,y] (by simp [hi,hx,hu,hy]) F (by simpa using hselect)
  have packFour (v : M → M) : vector ([i,x,u,y].map v) = ?[v i,v x,v u,v y] := by simp [vector]
  exact h.trans (congrArg F (packFour _))

section Fixed
variable (p g c : ℕ) (d : M) (helpers : List (Meaning M))
local notation "L" => RightWitness.standard (M := M) p g c
local notation "S" => signature p g c d helpers
local notation "I" => interpretation S

theorem chief_value (s i x : M) (hi : term i) (hx : term x) :
    (I).value s (RightWitness.chiefCall L i x) =
      (principal (functionLetter p) d).apply ?[(I).value s i,(I).value s x] := by
  simpa only [RightWitness.chiefCall,RightWitness.standard] using
    value_two S s (functionLetter p) i x (letter_cast 29 p) hi hx
      (principal (functionLetter p) d).apply (select_principal p g c d helpers)

theorem guard_call_value (s i x b y : M) (hi : term i) (hx : term x) (hb : term b) (hy : term y) :
    (I).value s (RightWitness.guardCall L i x b y) = (guard (functionLetter g) d).apply
      ?[(I).value s i,(I).value s x,(I).value s b,(I).value s y] := by
  simpa only [RightWitness.guardCall,RightWitness.standard] using
    value_four S s (functionLetter g) i x b y (letter_cast 29 g) hi hx hb hy
      (guard (functionLetter g) d).apply (select_guard p g c d helpers)

theorem check_call_value (hgc : g≠c) (s i x y w : M)
    (hi : term i) (hx : term x) (hy : term y) (hw : term w) :
    (I).value s (RightWitness.checkCall L i x y w) = (check (M := M) (functionLetter c)).apply
      ?[(I).value s i,(I).value s x,(I).value s y,(I).value s w] := by
  simpa only [RightWitness.checkCall,RightWitness.standard] using
    value_four S s (functionLetter c) i x y w (letter_cast 29 c) hi hx hy hw
      (check (M := M) (functionLetter c)).apply (select_check p g c hgc d helpers)

private theorem successor_value (s t : M) (ht : term t) :
    (I).value s (RightWitness.successor t)=(I).value s t+1 := by
  let u := unaryApplicationNumber (21:M) t
  have hl : length u=2 := application_length (by norm_num) (term_pos ht)
  have hc : primeProduct u (length u)=u := by
    rw [hl,primeProduct_two,application_head,application_argument]
  have hh : coordinate 0 u=21 := application_head _ _
  have hop := (I).compound s u (by rw [hl]; norm_num) hc (by rw [hh]; norm_num)
  change (I).value s u=_
  rw [hop]
  change operation S (coordinate 0 u) (length u) (operandValues (I).value s u)=_
  rw [hh,hl,operation,ite_eq_left (by norm_num)]
  have hz : (1:M)≠0 ∧ (1:M)<length u := by rw [hl]; norm_num
  rw [operandValues,ite_eq_left hz,application_argument]

theorem principal_schema_satisfied (hgc : g≠c) : satisfies I (RightWitness.principalSchema L var) := by
  intro s
  simp only [RightWitness.principalSchema,RightWitness.principalRow,equation_left,equation_right]
  rw [chief_value _ _ _ d helpers _ _ _ (var_term _) (var_term _),
    guard_call_value _ _ _ d helpers _ _ _ _ _ (var_term _) (var_term _)
      (RightWitness.check_term L (var_term _) (var_term _) (var_term _) (var_term _)) (var_term _),
    check_call_value _ _ _ d helpers hgc _ _ _ _ _ (var_term _) (var_term _) (var_term _) (var_term _)]
  exact principal_row _ _ _ d _ _ _ _

theorem guard_schema_satisfied : satisfies I (RightWitness.guardSchema L var) := by
  intro s
  simp only [RightWitness.guardSchema,RightWitness.guardRow,equation_left,equation_right]
  rw [guard_call_value _ _ _ d helpers _ _ _ _ _ (var_term _) (var_term _)
    (RightWitness.successor_term (var_term _)) (var_term _),
    successor_value p g c d helpers _ _ (var_term _)]
  exact positive_row _ d _ _ _ _

theorem system_members_satisfied (hgc : g≠c) {base : M} (hb : systemOK base)
    (hbase : ∀ e : M, memberAt base e → satisfies I e) (e : M)
    (he : memberAt (RightWitness.system base L) e) : satisfies I e := by
  rcases (RightWitness.system_members L hb e).mp he with (h | rfl) | rfl
  · exact hbase e h
  · exact guard_schema_satisfied p g c d helpers
  · exact principal_schema_satisfied p g c d helpers hgc

/-- The binary principal letter cannot produce a spurious numerical output
in any internally coded deduction from the augmented system. -/
theorem raw_binary_value (hgc : g≠c) {base : M} (hb : systemOK base)
    (hbase : ∀ e : M, memberAt base e → satisfies I e) {i x y w : M}
    (hw : derives (RightWitness.system base L) w)
    (hc : coordinate 0 w=equationNumber (RightWitness.chiefCall L (numeralValue i) (numeralValue x)) (numeralValue y)) :
    WitnessGuard.value.Evalb ![y,d,i,x] := by
  have h := finite_deduction_sound S _ (system_members_satisfied p g c d helpers hgc hb hbase) w hw (0:M)
  rw [hc,equation_left,equation_right,chief_value p g c d helpers 0 _ _
    (GroundSection.numeral_term i) (GroundSection.numeral_term x),
    numeral_value,numeral_value,numeral_value] at h
  have hv := principal_value (functionLetter p) d (?[i,x] : M)
  simpa only [h,nth_adjoin_zero,nth_adjoin_one] using hv

end Fixed

theorem raw_binary_history (p g c : ℕ) (hgc : g≠c) {base : M} (hb : systemOK base)
    (helpers : M → List (Meaning M))
    (hbase : ∀ (d q : M), memberAt base q → satisfies (interpretation (signature p g c d (helpers d))) q)
    {i x y w : M} (hw : derives (RightWitness.system base (RightWitness.standard p g c)) w)
    (hc : coordinate 0 w=equationNumber
      (RightWitness.chiefCall (RightWitness.standard p g c) (numeralValue i) (numeralValue x)) (numeralValue y)) :
    UniformTrace.graph.val.Evalb ![i,x,y] :=
  (WitnessGuard.every_default i x y).mpr (fun d =>
    raw_binary_value p g c d (helpers d) hgc hb (hbase d) hw hc)

end GuardInterpretation
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
