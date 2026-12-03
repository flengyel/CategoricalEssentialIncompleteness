/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneGroundEquations
public import CategoricalEssentialIncompleteness.V46KleeneFunctionTermsPA

/-! # Ground deductions for composition and primitive recursion

In a ground composition equation, Df10 evaluates one argument of the outer
function at a time. The marked occurrence can be at any position in a finite
list. In the successor equation of primitive recursion the previous result
is the second argument of the step function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundEquations
open KleeneEquational.Arithmetic FunctionTerms
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem map_fixed (xs : List M) (g : M → M) (hg : ∀ a∈xs, g a=a) : xs.map g=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.cons.injEq]
    exact ⟨hg a (List.mem_cons_self ..),ih fun b hb => hg b (List.mem_cons_of_mem _ hb)⟩

theorem closed_application {f : M} (hf : letter 29 f) (xs : List M) (h : ∀ a∈xs, ClosedTerm a) :
    ClosedTerm (app f xs) := by
  have terms (a : M) (ha : a∈xs) : term a := (h a ha).1
  refine ⟨app_term hf xs terms,?_⟩
  intro x t hx ht
  rw [substitution_app x t f xs hx ht hf terms,map_fixed xs _ (fun a ha => (h a ha).2 x t hx ht)]

def numericalApplication (f : M) (xs : List M) : M := app f (xs.map numeralValue)

theorem numericalApplication_closed {f : M} (hf : letter 29 f) (xs : List M) :
    ClosedTerm (numericalApplication f xs) := by
  apply closed_application hf
  intro a ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact closed_numeral v

theorem numericalApplication_numerical {f : M} (hf : letter 29 f) (xs : List M) :
    numericalApp (numericalApplication f xs) := by
  apply app_numerical hf
  intro a ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨v,FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr (numeral_lower v),rfl⟩

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem splice_property {P : M → Prop} {before after : List M} {v : M}
    (hb : ∀ a∈before, P a) (hv : P v) (ha : ∀ a∈after, P a) :
    ∀ a∈before++v::after, P a := by
  intro a hi
  rcases List.mem_append.mp hi with h | h
  · exact hb a h
  · rcases List.mem_cons.mp h with rfl | h
    · exact hv
    · exact ha a h

private theorem marker_letter : letter 25 (25 : M) :=
  ⟨0,FFL.FirstOrder.Arithmetic.zero_le _,(Rules.symbolValue_zero _ _).symm⟩

private theorem marker_term : term (25 : M) := (term_iff _).mpr (.inr (.inl marker_letter))

/-- Derive an equation by reducing one numerical call in its specified argument position. -/
theorem reduce_argument {z l f call : M} {before after : List M} (hf : letter 29 f)
    (hl : ClosedTerm l) (hc : ClosedTerm call) (hn : numericalApp call)
    (hb : ∀ a∈before, ClosedTerm a) (ha : ∀ a∈after, ClosedTerm a)
    (h : Derivable z l (app f (before++call::after))) {v : M}
    (hcall : Derivable z call (numeralValue v)) :
    Derivable z l (app f (before++numeralValue v::after)) := by
  let marked := app f (before++(25 : M)::after)
  have terms (a : M) (hterm : term a) : ∀ t∈before++a::after, term t :=
    splice_property (fun t ht => (hb t ht).1) hterm (fun t ht => (ha t ht).1)
  have mt : term marked := app_term hf _ (terms 25 marker_term)
  have fill (t : M) (ht : term t) : substitutionValue 25 t marked=app f (before++t::after) := by
    rw [show marked=app f (before++(25 : M)::after) by rfl,
      substitution_app 25 t f _ marker_letter ht hf (terms 25 marker_term),List.map_append,List.map_cons,
      map_fixed before _ (fun a h => (hb a h).2 25 t marker_letter ht),
      map_fixed after _ (fun a h => (ha a h).2 25 t marker_letter ht),substitutionValue_self]
  have at_position (t : M) (ht : term t) :
      coordinate ((before.length+1:ℕ):M) (app f (before++t::after))=t := by
    have len : before.length<(before++t::after).length := by simp
    have he := app_argument hf (before++t::after) (terms t ht) before.length len
    simpa only [List.getElem_append_right (le_refl before.length),Nat.sub_self,List.getElem_cons_zero] using he
  have hz : term (21 : M) := (term_iff _).mpr (.inl rfl)
  have occ : occurs marked 25 := by
    refine ⟨marker_letter,.inl mt,?_⟩
    intro he
    rw [fill 21 hz] at he
    have hbad := congrArg (coordinate ((before.length+1:ℕ):M)) he
    change coordinate _ (app f (before++(21:M)::after))=coordinate _ (app f (before++(25:M)::after)) at hbad
    rw [at_position 21 hz,at_position 25 marker_term] at hbad
    norm_num at hbad
  exact replace h hcall (equation_closed hl (closed_application hf _ (splice_property hb hc ha)))
    (numerical_equation hc.1 hn v) mt occ (fill call hc.1) (fill _ (GroundSection.numeral_term v))

/-- A numerical call together with a ground deduction of its result. -/
structure Reduction (z : M) where
  input : M
  output : M
  closed : ClosedTerm input
  numerical : numericalApp input
  proof : Derivable z input (numeralValue output)

def reduction {z f : M} (hf : letter 29 f) (args : List M) (v : M)
    (h : Derivable z (numericalApplication f args) (numeralValue v)) : Reduction z :=
  ⟨_,v,numericalApplication_closed hf args,numericalApplication_numerical hf args,h⟩

theorem reduce_arguments {z l f : M} (hf : letter 29 f) (hl : ClosedTerm l) (xs : List (Reduction z))
    (before : List M) (hb : ∀ a∈before, ClosedTerm a) :
    Derivable z l (app f (before++xs.map Reduction.input)) →
      Derivable z l (app f (before++xs.map (fun c => numeralValue c.output))) := by
  induction xs generalizing before with
  | nil => exact id
  | cons c cs ih =>
    intro h
    have hrest (a : M) (ha : a∈cs.map Reduction.input) : ClosedTerm a := by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      exact v.closed
    have h' := reduce_argument hf hl c.closed c.numerical hb hrest h c.proof
    have hb' : ∀ a∈before++[numeralValue c.output], ClosedTerm a :=
      splice_property hb (closed_numeral _) (by simp)
    have h'' := ih (before++[numeralValue c.output]) hb' (by simpa [List.append_assoc] using h')
    simpa [List.append_assoc] using h''

theorem composition_deduction {z l f v : M} (hf : letter 29 f) (hl : ClosedTerm l)
    (xs : List (Reduction z)) (row : Derivable z l (app f (xs.map Reduction.input)))
    (outer : Derivable z (numericalApplication f (xs.map Reduction.output)) (numeralValue v)) :
    Derivable z l (numeralValue v) := by
  have h := reduce_arguments hf hl xs [] (by simp) (by simpa using row)
  have h' : Derivable z l (numericalApplication f (xs.map Reduction.output)) := by
    simpa [numericalApplication,List.map_map,Function.comp_def] using h
  exact replace_call h' v outer hl (numericalApplication_closed hf _) (numericalApplication_numerical hf _)

theorem recursion_successor_deduction {z l f v j : M} (hf : letter 29 f) (hl : ClosedTerm l)
    (parameters : List M) (previous : Reduction z)
    (row : Derivable z l (app f (numeralValue j::previous.input::parameters.map numeralValue)))
    (step : Derivable z (numericalApplication f (j::previous.output::parameters)) (numeralValue v)) :
    Derivable z l (numeralValue v) := by
  have hb : ∀ a∈[numeralValue j], ClosedTerm a := by simp [closed_numeral]
  have ha : ∀ a∈parameters.map numeralValue, ClosedTerm a := by
    intro a h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact closed_numeral u
  have h := reduce_argument hf hl previous.closed previous.numerical hb ha row previous.proof
  let args := j :: previous.output :: parameters
  change Derivable z l (numericalApplication f args) at h
  exact replace_call h v step hl (numericalApplication_closed hf args) (numericalApplication_numerical hf args)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundEquations
