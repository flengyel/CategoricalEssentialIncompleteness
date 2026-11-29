/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingTypedHoms
public import CategoricalEssentialIncompleteness.V46MillerCategoryTuring

/-! # Evaluation of uniformly represented computations

The evaluation morphism of §9 has the prescribed oracle graph and is a Turing
morphism for the chosen coding.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open _root_.CategoricalEssentialIncompleteness.V46.Miller.Uniform
attribute [instance 2000] Uniform.nativeRestriction

variable {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
  (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (a : Point)

def compilerIndex := Classical.choose (atCanonicalNames h.toEffectiveEnumeration b hb)

theorem compilerIndex_spec : Computable (compilerIndex h b hb) ∧ ∀ e p n,
    OracleProgram.numberedEval (compilerIndex h b hb e) p n =
      E e (p ∘ (namePermutation b).symm) n :=
  Classical.choose_spec (atCanonicalNames h.toEffectiveEnumeration b hb)

/-- The evaluator whose first argument is an index in the supplied numbering. -/
def evaluator : product (N (Family.ofPoint a)) (N (Family.ofPoint a)) ⟶ N (Family.ofPoint a) :=
  productMap
    (totalFromFunction (X := N (Family.ofPoint a)) (Y := N (Family.ofPoint a))
      (compilerIndex h b hb) (compilerIndex_spec h b hb).1)
      (𝟙 (N (Family.ofPoint a))) ≫ Uniform.tau a

theorem evaluator_graph (e n m : ℕ) : m ∈ (evaluator h b hb a).val (e,n) ↔
    ∀ p, decodeName b p = a → m ∈ E e p n := by
  simp only [evaluator, comp_val, productMap_val, id_val, totalFromFunction,
    ofPartrec, Part.bind_some, Part.map_some]
  rw [Uniform.tau_graph]
  constructor
  · intro hall p hp
    have hh := hall (p ∘ namePermutation b) ((decodeName_canonical b p).trans hp)
    rw [(compilerIndex_spec h b hb).2] at hh
    simpa [Function.comp_def] using hh
  · intro hall p hp
    rw [(compilerIndex_spec h b hb).2]
    exact hall _ ((decodeName_inverse b p).trans hp)

theorem evaluator_turing : RecursionCategory.IsTuringMorphism (evaluator h b hb a) := by
  intro Y f
  obtain ⟨d,hd⟩ := f.represented
  obtain ⟨t,ht,te⟩ := atForeignNames h b hb
  let code (x : carrier (Family.ofPoint a) Y) := t (parameterIndex d Y x)
  have hcode : Computable code := ht.comp (parameterIndex_computable d Y)
  let r : Y ⟶ N (Family.ofPoint a) := totalFromFunction code hcode
  refine ⟨r, ?_, ?_⟩
  · change PCategoryStruct.rst r = 𝟙 Y
    rw [induced_restriction]
    exact totalFromFunction_total _ _
  · change productMap r (𝟙 (N (Family.ofPoint a))) ≫ evaluator h b hb a = f
    apply hom_ext_mem
    rintro ⟨x,n⟩ m
    simp only [comp_val, productMap_val, id_val, r, totalFromFunction, ofPartrec,
      Part.bind_some, Part.map_some]
    rw [evaluator_graph]
    constructor
    · intro hall
      obtain ⟨p,hp⟩ := name_nonempty b a
      have hm := hall p hp
      rw [show code x = t (parameterIndex d Y x) from rfl, te, parameterIndex_eval] at hm
      exact (hd _ ((decodeName_canonical b p).trans hp) (x,n) m).mpr hm
    · intro hm p hp
      rw [show code x = t (parameterIndex d Y x) from rfl, te, parameterIndex_eval]
      exact (hd _ ((decodeName_canonical b p).trans hp) (x,n) m).mp hm

end CategoricalEssentialIncompleteness.V46.Miller.Coding
