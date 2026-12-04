/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneWitnessReplacementPA

/-! # Equations with the output and witness as right-side variables

Kleene uses an extra right-side variable followed by a numerical test
in §57, pp. 279–280. Here the two extra variables in the principal
equation range over the proposed output and its certificate. The guard
returns the proposed output when its test argument is a successor.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
open KleeneEquational.Arithmetic FunctionTerms

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance rightWitnessISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

structure Letters (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  chief : M
  guard : M
  checker : M
  chief_letter : letter 29 chief
  guard_letter : letter 29 guard
  checker_letter : letter 29 checker

def standard (g h c : ℕ) : Letters M :=
  ⟨(functionLetter g:M),(functionLetter h:M),(functionLetter c:M),letter_cast 29 g,letter_cast 29 h,letter_cast 29 c⟩

def chiefCall (L : Letters M) (i x : M) : M := app L.chief [i,x]
def guardCall (L : Letters M) (i x b y : M) : M := app L.guard [i,x,b,y]
def checkCall (L : Letters M) (i x y w : M) : M := app L.checker [i,x,y,w]
def successor (t : M) : M := unaryApplicationNumber 21 t

def principalRow (L : Letters M) (i x y w : M) : M :=
  equationNumber (chiefCall L i x) (guardCall L i x (checkCall L i x y w) y)

def guardRow (L : Letters M) (i x y t : M) : M := equationNumber (guardCall L i x (successor t) y) y

def principalSchema (L : Letters M) (v : ℕ → M) : M := principalRow L (v 0) (v 1) (v 2) (v 3)
def guardSchema (L : Letters M) (v : ℕ → M) : M := guardRow L (v 0) (v 1) (v 2) (v 3)

def system (d : M) (L : Letters M) : M := appendField (appendField d (guardSchema L var)) (principalSchema L var)

theorem chief_term (L : Letters M) {i x : M} (hi : term i) (hx : term x) : term (chiefCall L i x) :=
  app_term L.chief_letter _ (by simp [hi,hx])

theorem guard_term (L : Letters M) {i x b y : M} (hi : term i) (hx : term x) (hb : term b) (hy : term y) :
    term (guardCall L i x b y) := app_term L.guard_letter _ (by simp [hi,hx,hb,hy])

theorem check_term (L : Letters M) {i x y w : M} (hi : term i) (hx : term x) (hy : term y) (hw : term w) :
    term (checkCall L i x y w) := app_term L.checker_letter _ (by simp [hi,hx,hy,hw])

theorem successor_term {t : M} (ht : term t) : term (successor t) := by
  let z := unaryApplicationNumber (21:M) t
  have hl : length z=2 := application_length (by norm_num) (term_pos ht)
  have hcanon : primeProduct z (length z)=z := by
    rw [hl,primeProduct_two,application_head,application_argument]
  apply (term_iff z).mpr
  refine .inr (.inr ⟨hcanon,.inl ⟨hl,application_head _ _,coordinate_lt (unaryApplicationNumber_pos _ _) 1,?_⟩⟩)
  change term (coordinate 1 (unaryApplicationNumber (21:M) t))
  rwa [application_argument]

theorem principal_ok (L : Letters M) {i x y w : M} (hi : term i) (hx : term x) (hy : term y) (hw : term w) :
    equationOK (principalRow L i x y w) :=
  equation_ok (chief_term L hi hx) (guard_term L hi hx (check_term L hi hx hy hw) hy)

theorem guard_ok (L : Letters M) {i x y t : M} (hi : term i) (hx : term x) (hy : term y) (ht : term t) :
    equationOK (guardRow L i x y t) := equation_ok (guard_term L hi hx (successor_term ht) hy) hy

theorem system_members (L : Letters M) {d : M} (hd : systemOK d) (q : M) :
    memberAt (system d L) q ↔ (memberAt d q ∨ q=guardSchema L var) ∨ q=principalSchema L var := by
  have hg : equationOK (guardSchema L var) := guard_ok L (var_term 0) (var_term 1) (var_term 2) (var_term 3)
  have hp : equationOK (principalSchema L var) := principal_ok L (var_term 0) (var_term 1) (var_term 2) (var_term 3)
  rw [system,memberAt_appendField (systemOK_appendField hd hg) hp,memberAt_appendField hd hg]

theorem system_ok (L : Letters M) {d : M} (hd : systemOK d) : systemOK (system d L) :=
  systemOK_appendField
    (systemOK_appendField hd (guard_ok L (var_term 0) (var_term 1) (var_term 2) (var_term 3)))
    (principal_ok L (var_term 0) (var_term 1) (var_term 2) (var_term 3))

theorem principal_letter (L : Letters M) {d : M} (hd : systemOK d) : principalFunction (system d L)=L.chief := by
  have hg : equationOK (guardSchema L var) := guard_ok L (var_term 0) (var_term 1) (var_term 2) (var_term 3)
  have hp : equationOK (principalSchema L var) := principal_ok L (var_term 0) (var_term 1) (var_term 2) (var_term 3)
  rw [system,principalFunction,finalEquation_appendField (systemOK_appendField hd hg).1 (equationOK_pos hp),
    principalSchema,principalRow,equation_left]
  exact app_head L.chief_letter _ (by simp [var_term])

theorem substitute_chief (L : Letters M) {v t i x : M} (hv : letter 25 v) (ht : term t) (hi : term i) (hx : term x) :
    substitutionValue v t (chiefCall L i x)=chiefCall L (substitutionValue v t i) (substitutionValue v t x) :=
  substitution_app v t _ _ hv ht L.chief_letter (by simp [hi,hx])

theorem substitute_guard (L : Letters M) {v t i x b y : M} (hv : letter 25 v) (ht : term t)
    (hi : term i) (hx : term x) (hb : term b) (hy : term y) :
    substitutionValue v t (guardCall L i x b y)=guardCall L (substitutionValue v t i) (substitutionValue v t x)
      (substitutionValue v t b) (substitutionValue v t y) :=
  substitution_app v t _ _ hv ht L.guard_letter (by simp [hi,hx,hb,hy])

theorem substitute_check (L : Letters M) {v t i x y w : M} (hv : letter 25 v) (ht : term t)
    (hi : term i) (hx : term x) (hy : term y) (hw : term w) :
    substitutionValue v t (checkCall L i x y w)=checkCall L (substitutionValue v t i) (substitutionValue v t x)
      (substitutionValue v t y) (substitutionValue v t w) :=
  substitution_app v t _ _ hv ht L.checker_letter (by simp [hi,hx,hy,hw])

private theorem substitute_principalSchema (L : Letters M) (u : ℕ → M) (hu : ∀ j, term (u j))
    (v t : M) (hv : letter 25 v) (ht : term t) :
    substitutionValue v t (principalSchema L u)=principalSchema L (fun j => substitutionValue v t (u j)) := by
  have hc := check_term L (hu 0) (hu 1) (hu 2) (hu 3)
  rw [principalSchema,principalRow,substitution_equation v t _ _ hv ht (chief_term L (hu 0) (hu 1))
    (guard_term L (hu 0) (hu 1) hc (hu 2)),substitute_chief L hv ht (hu 0) (hu 1),
    substitute_guard L hv ht (hu 0) (hu 1) hc (hu 2),substitute_check L hv ht (hu 0) (hu 1) (hu 2) (hu 3)]
  rfl

private theorem substitute_guardSchema (L : Letters M) (u : ℕ → M) (hu : ∀ j, term (u j))
    (v t : M) (hv : letter 25 v) (ht : term t) :
    substitutionValue v t (guardSchema L u)=guardSchema L (fun j => substitutionValue v t (u j)) := by
  have hsu : substitutionValue v t (successor (u 3))=successor (substitutionValue v t (u 3)) :=
    IdentitySystem.substitution_twoFields v t 21 _ hv ht (by norm_num) (by norm_num) (term_pos (hu 3))
  rw [guardSchema,guardRow,substitution_equation v t _ _ hv ht
    (guard_term L (hu 0) (hu 1) (successor_term (hu 3)) (hu 2)) (hu 2),
    substitute_guard L hv ht (hu 0) (hu 1) (successor_term (hu 3)) (hu 2),hsu]
  rfl

private def values (i x y w : M) : ℕ → M
  | 0 => i
  | 1 => x
  | 2 => y
  | _ => w

private theorem atFour (i x y w : M) (k : ℕ) (hk : k<4) :
    assignment (values i x y w) 4 k=numeralValue (values i x y w k) := ite_eq_left hk

theorem principal_instance (L : Letters M) {z : M} (hp : memberAt z (principalSchema L var)) (i x y w : M) :
    provesNumber z (principalRow L (numeralValue i) (numeralValue x) (numeralValue y) (numeralValue w)) := by
  have h := proves_instances z (principalSchema L) hp (substitute_principalSchema L) (values i x y w) 4
  change provesNumber z (principalRow L _ _ _ _) at h
  simpa only [atFour i x y w 0 (by decide),atFour i x y w 1 (by decide),atFour i x y w 2 (by decide),
    atFour i x y w 3 (by decide),values] using h

theorem guard_instance (L : Letters M) {z : M} (hg : memberAt z (guardSchema L var)) (i x y : M) :
    provesNumber z (equationNumber (guardCall L (numeralValue i) (numeralValue x) (numeralValue 1) (numeralValue y))
      (numeralValue y)) := by
  have h := proves_instances z (guardSchema L) hg (substitute_guardSchema L) (values i x y 0) 4
  change provesNumber z (guardRow L _ _ _ _) at h
  have h1 : successor (numeralValue (0:M))=numeralValue 1 := by
    simpa only [zero_add,successor,IdentitySystem.twoFields] using (IdentitySystem.numeral_succ_two (0:M)).symm
  simpa only [atFour i x y 0 0 (by decide),atFour i x y 0 1 (by decide),atFour i x y 0 2 (by decide),
    atFour i x y 0 3 (by decide),values,guardRow,h1] using h

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
