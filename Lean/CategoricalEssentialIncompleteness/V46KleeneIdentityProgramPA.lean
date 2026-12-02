/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneIdentityContextsPA
public import CategoricalEssentialIncompleteness.V46KleenePrincipalComputationPA
public import CategoricalEssentialIncompleteness.V46KleeneSingletonSystemPA

/-! # Deductions from the single equation f(a) = a

Kleene's §56 Df12 admits only its initial equation and one Df9 numeral
substitution into that equation. Its Df13 test therefore accepts exactly one
deduction code for each input, and §57 selects that very code.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
namespace IdentitySystem
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

local instance identityISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem first_three {j : M} (hl : j < 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  have h23 : (2 : M) + 1 = 3 := by norm_num
  have hj : j ≤ 2 := FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp (by simpa only [h23] using hl)
  rcases hj.lt_or_eq with h | h
  · exact (lt_two_cases h).elim Or.inl (fun e => .inr (.inl e))
  · exact .inr (.inr h)

private theorem eq_substitution (v t l r : M) (hv : letter 25 v) (ht : term t)
    (hl : 0 < l) (hr : 0 < r) :
    substitutionValue v t (equationNumber l r) =
      equationNumber (substitutionValue v t l) (substitutionValue v t r) := by
  have he := equation_length hl hr
  have hnvar : ¬letter 25 (equationNumber l r) := by
    intro h
    rcases variable_head h with h | h <;> rw [equation_head] at h <;> norm_num at h
  have hn : equationNumber l r ≠ v := by
    intro h; apply hnvar; rwa [h]
  have hzero : equationNumber l r ≠ (21 : M) := by
    intro h
    have hh := congrArg (coordinate 0) h
    have hc : coordinate 0 (21 : M)=0 ∨ coordinate 0 (21 : M)=23 := by
      simpa only [numeral_zero] using numeral_head (0 : M)
    rw [equation_head] at hh
    rcases hc with h0 | h23
    · rw [h0] at hh; norm_num at hh
    · rw [h23] at hh; norm_num at hh
  have hna : ¬(equationNumber l r = 21 ∨ letter 25 (equationNumber l r)) := fun h => h.elim hzero hnvar
  have hlen : 0 < length (equationNumber l r) := by rw [he]; norm_num
  have hh : 0 < coordinate 0 (equationNumber l r) := by rw [equation_head]; norm_num
  symm
  apply (substitutionValue_iff_fields _ v t _ ht (equationNumber_pos _ _) hlen hh hn hna).mpr
  refine ⟨(equation_length (substitutionValue_pos v t l (term_pos ht))
    (substitutionValue_pos v t r (term_pos ht))).trans he.symm, by simp only [equation_head], ?_⟩
  intro i hi h0
  have hi' : i < 3 := by simpa only [he] using hi
  rcases (first_three hi').resolve_left h0 with rfl | rfl <;> simp only [equation_left, equation_right]

private theorem base_letter (b : ℕ) : letter b (b : M) :=
  ⟨0, FFL.FirstOrder.Arithmetic.zero_le _, (Rules.symbolValue_zero _ _).symm⟩

private theorem numeral_ne_variable (k : M) {v : M} (hv : letter 25 v) : numeralValue k ≠ v := by
  intro h
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ k with rfl | ⟨j, rfl⟩
  · rw [numeral_zero] at h
    rcases letter_base_or_gt_subscript hv with hb | hb <;> rw [← h] at hb <;> norm_num at hb
  · have hh := congrArg (coordinate 0) h
    rw [numeral_succ_two, application_head] at hh
    rcases variable_head hv with h0 | h27
    · rw [h0] at hh; norm_num at hh
    · rw [h27] at hh; norm_num at hh

private theorem numeralCode_iff (t : M) : numeralCode t ↔ ∃ k : M, t=numeralValue k := by
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k,h⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr (numeral_lower k), rfl⟩

private theorem term_two_fields (h t : M) (ht : term t) (hh : h=23 ∨ letter 29 h) :
    term (twoFields h t) := by
  have hpos : 0<h := hh.elim (fun e => by rw [e]; norm_num) (letter_pos (by decide : 0<29))
  have hlen := application_length hpos (term_pos ht)
  have hcanon : primeProduct (twoFields h t) (length (twoFields h t)) = twoFields h t := by
    apply primeProduct_of_zero_tail (unaryApplicationNumber_pos _ _)
    intro j hj
    rw [hlen] at hj
    have h0 : j≠0 := by rintro rfl; norm_num at hj
    have h1 : j≠1 := by rintro rfl; norm_num at hj
    simp only [coordinate_unaryApplicationNumber, ite_eq_right h0, ite_eq_right h1, add_zero]
  apply (term_iff _).mpr
  refine .inr (.inr ⟨hcanon, ?_⟩)
  rcases hh with rfl | hh
  · exact .inl ⟨hlen, application_head _ _, coordinate_lt (unaryApplicationNumber_pos _ _) 1,
      by change term (coordinate 1 _); rwa [application_argument]⟩
  · refine .inr ⟨by rw [hlen]; norm_num, by simpa only [application_head] using hh, ?_⟩
    intro j hj
    rcases lt_two_cases (by simpa only [hlen] using hj) with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨coordinate_lt (unaryApplicationNumber_pos _ _) 1, by change term (coordinate 1 _); rwa [application_argument]⟩

private theorem term_numeral (k : M) : term (numeralValue k) := by
  induction k using ISigma1.sigma1_succ_induction
  · let N : 𝚺₁.Semiformula M 2 := numeralGraph.rew Rew.emb
    let T : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
    exact ⟨.mkSigma “k. ∃ n, !N.val n k ∧ !T.val n”, by intro v; simp [N, T]⟩
  case zero => rw [numeral_zero]; exact (term_iff _).mpr (.inl rfl)
  case succ k ih => rw [numeral_succ_two]; exact term_two_fields _ _ ih (.inl rfl)

private theorem term_var : term (25 : M) := (term_iff _).mpr (.inr (.inl (base_letter 25)))

private theorem term_zero : term (21 : M) := (term_iff _).mpr (.inl rfl)

/-- The equation with code (15,(29,t),t). -/
def row (t : M) : M := equationNumber (twoFields 29 t) t

@[simp] theorem row_left (t : M) : coordinate 1 (row t)=twoFields 29 t := equation_left _ _
@[simp] theorem row_right (t : M) : coordinate 2 (row t)=t := equation_right _ _

private theorem row_ok {t : M} (ht : term t) : equationOK (row t) := by
  simp only [equationOK, row_left, row_right]
  exact ⟨rfl, term_two_fields 29 t ht (.inr (base_letter 29)), ht⟩

private theorem row_pos (t : M) : 0 < row t := equationNumber_pos _ _
private theorem input_lt_row (t : M) : t < row t := by
  simpa only [row_right] using coordinate_lt (row_pos t) 2

private theorem subst_row (v t q : M) (hv : letter 25 v) (ht : term t) (hq : 0<q) :
    substitutionValue v t (row q)=row (substitutionValue v t q) := by
  change substitutionValue v t (equationNumber (twoFields 29 q) q) =
    equationNumber (twoFields 29 (substitutionValue v t q)) (substitutionValue v t q)
  rw [eq_substitution v t _ q hv ht (unaryApplicationNumber_pos _ _) hq,
    substitution_twoFields v t 29 q hv ht (by norm_num) (by norm_num) hq]

private theorem occurs_open_row (v : M) : occurs (row 25) v ↔ v=25 := by
  constructor
  · intro h
    by_contra hne
    apply h.2.2
    rw [subst_row v 21 25 h.1 term_zero (by norm_num),
      substitutionValue_atom v 21 25 (Ne.symm hne) (.inr (base_letter 25))]
  · rintro rfl
    refine ⟨base_letter 25, .inr (row_ok term_var), ?_⟩
    rw [subst_row 25 21 25 (base_letter 25) term_zero (by norm_num), substitutionValue_self]
    intro he
    have hh := congrArg (coordinate 2) he
    simp only [row_right] at hh
    norm_num at hh

private theorem closed_row (k : M) : closedEq (row (numeralValue k)) := by
  refine ⟨row_ok (term_numeral k), ?_⟩
  intro v _ h
  apply h.2.2
  rw [subst_row v 21 _ h.1 term_zero (numeralValue_pos k), substitution_numeral v 21 k h.1 term_zero]

theorem unary_open_row (c : M) : unaryStep c (row 25) ↔ ∃ k : M, c=row (numeralValue k) := by
  constructor
  · rintro ⟨_, v, _, n, _, hv, hn, hs⟩
    obtain rfl := (occurs_open_row _).mp hv
    obtain ⟨k, rfl⟩ := (numeralCode_iff n).mp hn
    refine ⟨k, ?_⟩
    rw [hs.2.2.2, subst_row 25 _ 25 (base_letter 25) hs.1 (by norm_num), substitutionValue_self]
  · rintro ⟨k, rfl⟩
    have ht := term_numeral k
    refine ⟨row_ok term_var, 25, input_lt_row _, numeralValue k, input_lt_row _,
      (occurs_open_row _).mpr rfl, (numeralCode_iff _).mpr ⟨k,rfl⟩,
      ht, base_letter 25, .inr (row_ok term_var), ?_⟩
    rw [subst_row 25 _ 25 (base_letter 25) ht (by norm_num), substitutionValue_self]

private theorem no_unary_closed_row (c k : M) : ¬unaryStep c (row (numeralValue k)) := by
  rintro ⟨_, v, hv, n, _, ho, _, _⟩
  exact (closed_row k).2 v hv ho

private theorem no_binary_open_left (c e : M) : ¬binaryStep c (row 25) e := by
  intro h
  exact h.2.1.2 25 (input_lt_row _) ((occurs_open_row _).mpr rfl)

private theorem no_binary_open_right (c d : M) : ¬binaryStep c d (row 25) := by
  intro h
  obtain ⟨k, hk⟩ := (numeralCode_iff _).mp h.1.2.2
  exact numeral_ne_variable k (base_letter 25) (hk.symm.trans (row_right _))

theorem no_binary_closed_rows (c k j : M) :
    ¬binaryStep c (row (numeralValue k)) (row (numeralValue j)) := by
  intro h
  exact no_numeral_application_context _ k j _ _ (by simpa only [row_left, row_right] using h.2.2.2)

/-- The singleton program and its initial deduction have the same code. -/
def program (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : M := power 2 (row (25 : M))

/-- Df12's one-premise tree for numeral instantiation. -/
def instanceTree (i k : M) : M := twoFields (row (numeralValue k)) i

private theorem program_root : coordinate 0 (program M) = row (25 : M) :=
  coordinate_zero_power _

private theorem tree_root (i k : M) : coordinate 0 (instanceTree i k) = row (numeralValue k) :=
  application_head _ _

private theorem tree_premise (i k : M) : coordinate 1 (instanceTree i k) = i :=
  application_argument _ _

private theorem program_initial (w : M) : isInitial (program M) w ↔ w=program M := by
  rw [isInitial_iff]
  constructor
  · rintro ⟨c, hc, hw⟩
    obtain ⟨_, rfl⟩ := (memberAt_power _ _).mp hc
    exact hw
  · rintro rfl
    exact ⟨_, (memberAt_power _ _).mpr ⟨row_ok term_var, rfl⟩, rfl⟩

private theorem program_derives : derives (program M) (program M) :=
  (derives_iff _ _).mpr (.inl ((program_initial _).mpr rfl))

private theorem instanceTree_derives (k : M) : derives (program M) (instanceTree (program M) k) := by
  apply (derives_iff _ _).mpr
  refine .inr (.inl ⟨?_, by simpa only [tree_premise] using (program_derives (M := M))⟩)
  rw [tree_premise]
  constructor
  · change twoFields (row (numeralValue k)) (program M) =
      twoFields (coordinate 0 (instanceTree (program M) k)) (program M)
    rw [tree_root]
  · rw [tree_root, program_root]
    exact (unary_open_row _).mpr ⟨k, rfl⟩

private def instanceTreeGraph : 𝚺₁.Semisentence 3 :=
  let N := numeralGraph
  let C := Rules.conclusionShape
  let P := powerGraph
  .mkSigma “w k i. ∃ n c p q,
    !N.val n k ∧ !C.val c 29 k n ∧ !P.val p c 2 ∧ !P.val q i 3 ∧ w=p*q”

@[simp] private theorem instanceTreeGraph_eval (w k i : M) :
    instanceTreeGraph.val.Evalb ![w,k,i] ↔ w=instanceTree i k := by
  simp [instanceTreeGraph, Rules.conclusionShape_eval, Rules.expectedEquation,
    numeral_eq_natCast_app, instanceTree, row, twoFields, unaryApplicationNumber]

/-- Classification of all internal Df12 deductions from the singleton. -/
theorem derives_iff_instanceTree (w : M) :
    derives (program M) w ↔ w=program M ∨ ∃ k : M, w=instanceTree (program M) k := by
  constructor
  · induction w using ISigma1.sigma1_order_induction
    · let i := program M
      let D : 𝚷₁.Semiformula M 2 := deductionTest.pi.rew Rew.emb
      let W : 𝚺₁.Semiformula M 3 := instanceTreeGraph.rew Rew.emb
      exact ⟨.mkSigma “w. !D.val w &i → w=&i ∨ ∃ k, !W.val w k &i”,
        by intro v; simp [D, W, i]⟩
    case ind w ih =>
      intro hd
      rcases (derives_rule _ _).mp hd with hleaf |
        ⟨s, hslt, ⟨_, hu⟩, hs⟩ | ⟨s, hslt, t, htlt, ⟨_, _, hb⟩, hs, ht⟩
      · exact .inl ((program_initial w).mp hleaf)
      · rcases ih s hslt hs with hs0 | ⟨k, hsk⟩
        · have hstep := hu.2
          rw [hs0, program_root] at hstep
          obtain ⟨k, hk⟩ := (unary_open_row _).mp hstep
          exact .inr ⟨k, by simpa only [instanceTree, twoFields, unaryApplicationNumber, hk, hs0] using hu.1⟩
        · have hstep := hu.2
          rw [hsk, tree_root] at hstep
          exact (no_unary_closed_row _ k hstep).elim
      · have hstep := hb.2
        rcases ih s hslt hs with hs0 | ⟨k, hsk⟩
        · rw [hs0, program_root] at hstep
          exact (no_binary_open_left _ _ hstep).elim
        · rw [hsk, tree_root] at hstep
          rcases ih t htlt ht with ht0 | ⟨j, htj⟩
          · rw [ht0, program_root] at hstep
            exact (no_binary_open_right _ _ hstep).elim
          · rw [htj, tree_root] at hstep
            exact (no_binary_closed_rows _ _ _ hstep).elim
  · rintro (rfl | ⟨k, rfl⟩)
    · exact program_derives
    · exact instanceTree_derives k

private theorem principal_program : principalFunction (program M) = 29 := by
  rw [principalFunction, program, finalEquation_power (row_pos _), row_left, application_head]

private theorem principal_tree_iff (k x : M) :
    principalConclusion (program M) x (instanceTree (program M) k) ↔ k=x := by
  constructor
  · intro h
    have he := h.2.1
    rw [principal_program, tree_root, row_right] at he
    have ha := congrArg (fun z : M => coordinate 1 (coordinate 1 z)) he
    apply numeral_strictMono.injective
    change coordinate 1 (coordinate 1 (equationNumber (twoFields 29 (numeralValue k)) _)) =
      coordinate 1 (coordinate 1 (equationNumber (twoFields 29 (numeralValue x)) _)) at ha
    simpa only [equation_left, application_argument] using ha
  · rintro rfl
    refine ⟨by rw [principal_program]; exact base_letter 29, ?_, ?_⟩
    · rw [principal_program, tree_root, row_right]
      rfl
    · rw [tree_root, row_right]
      exact (numeralCode_iff _).mpr ⟨k, rfl⟩

/-- Kleene's Df13 accepts the one displayed deduction on each model input. -/
theorem accepted_iff_instanceTree (x w : M) : accepted (program M) x w ↔ w=instanceTree (program M) x := by
  constructor
  · rintro ⟨hd, hc⟩
    rcases (derives_iff_instanceTree w).mp hd with h | ⟨k, rfl⟩
    · rw [h] at hc
      have hn := hc.2.2
      rw [program_root, row_right] at hn
      obtain ⟨j, hj⟩ := (numeralCode_iff _).mp hn
      exact (numeral_ne_variable j (base_letter 25) hj.symm).elim
    · rw [(principal_tree_iff k x).mp hc]
  · rintro rfl
    exact ⟨instanceTree_derives x, (principal_tree_iff x x).mpr rfl⟩

theorem firstAccepted_iff_instanceTree (x w : M) :
    firstAccepted (program M) x w ↔ w=instanceTree (program M) x := by
  constructor
  · exact fun h => (accepted_iff_instanceTree x w).mp h.1
  · rintro rfl
    refine ⟨(accepted_iff_instanceTree x _).mpr rfl, ?_⟩
    intro r hr ha
    exact (ne_of_lt hr) ((accepted_iff_instanceTree x r).mp ha)

/-- The original right-hand numeral of every successful computation is the
numeral for its input. -/
theorem graph_iff (x y : M) : computationGraph.val.Evalb ![program M,x,y] ↔ y=x := by
  rw [computationGraph_eval]
  constructor
  · rintro ⟨w, hw, ho⟩
    obtain rfl := (firstAccepted_iff_instanceTree x w).mp hw
    have hc := (principal_tree_iff x x).mpr rfl
    have hnum := (principalConclusion_output hc y).mp ho
    rw [tree_root, row_right] at hnum
    exact (numeral_strictMono.injective hnum).symm
  · intro hy
    subst y
    refine ⟨_, (firstAccepted_iff_instanceTree x _).mpr rfl, ?_⟩
    apply (principalConclusion_output ((principal_tree_iff x x).mpr rfl) x).mpr
    rw [tree_root, row_right]

private def applicationCode (f v : ℕ) : ℕ := 2^f * 3^v

private def equationCode (l r : ℕ) : ℕ := 2^15 * 3^l * 5^r

/-- The singleton number for the equation whose base function has argument
and right-hand side of code `v`. -/
def singletonRowCode (v : ℕ) : ℕ := 2^(2^15 * 3^(2^29 * 3^v) * 5^v)

/-- Standard number of the one-equation system, in Kleene's prime tuples. -/
def identityIndex : ℕ := singletonRowCode 25

private theorem power_numerals (b n : ℕ) : power (b : M) (n : M) = ((b^n : ℕ) : M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, power_succ, ih, pow_succ, Nat.cast_mul]

private theorem application_cast (f v : ℕ) :
    twoFields (f : M) (v : M) = (applicationCode f v : M) := by
  change power 2 (f : M) * power 3 (v : M) = ((2^f * 3^v : ℕ) : M)
  rw [Nat.cast_mul]
  exact congrArg₂ (fun a b : M => a*b) (power_numerals 2 f) (power_numerals 3 v)

private theorem equation_cast (l r : ℕ) :
    equationNumber (l : M) (r : M) = (equationCode l r : M) := by
  change power 2 15 * power 3 (l : M) * power 5 (r : M) = ((2^15 * 3^l * 5^r : ℕ) : M)
  simp only [Nat.cast_mul]
  exact congrArg₂ (fun a b : M => a*b)
    (congrArg₂ (fun a b : M => a*b) (power_numerals 2 15) (power_numerals 3 l))
    (power_numerals 5 r)

private theorem system_cast (v : ℕ) : power 2 (row (v : M)) = (singletonRowCode v : M) := by
  have ha : twoFields (29 : M) (v : M) = (applicationCode 29 v : M) := by
    simpa only [Nat.cast_ofNat] using application_cast (M := M) 29 v
  change power 2 (equationNumber (twoFields (29 : M) (v : M)) (v : M)) =
    ((2^(equationCode (applicationCode 29 v) v) : ℕ) : M)
  rw [ha, equation_cast]
  simpa only [Nat.cast_ofNat] using
    power_numerals (M := M) 2 (equationCode (applicationCode 29 v) v)

/-- The internal system code is the numeral for one fixed standard number. -/
theorem program_value : program M = (identityIndex : M) := by
  have hv : (25 : M) = ((25 : ℕ) : M) := by norm_num
  unfold program identityIndex
  exact (congrArg (fun v : M => power 2 (row v)) hv).trans (system_cast (M := M) 25)

/-- The universal graph sentence for the identity chosen after Lemma 6.1. -/
def identitySentence : ArithmeticSentence :=
  let G := computationGraph
  “∀ x y, !G.val !!identityIndex x y ↔ y=x”

theorem identity_PA : 𝗣𝗔 ⊢ identitySentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h (x y : M) : computationGraph.val.Evalb ![(identityIndex : M),x,y] ↔ y=x := by
    rw [← program_value (M := M)]
    exact graph_iff x y
  simpa [models_iff, identitySentence, numeral_eq_natCast_app] using h

end IdentitySystem
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
