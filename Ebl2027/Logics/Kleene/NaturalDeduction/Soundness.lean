/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Ebl2027.Logics.Kleene.NaturalDeduction.Basic

/-! # Soundness of natural deduction for K3

Every derivable judgement is valid: one half of Theorem 23 of [Multlog2024]. The proof is by
induction on the derivation, by cases on the values of the formulas that a rule acts on.

## Main results

- `Kleene.NaturalDeduction.Derivation.valid`: the judgement of a derivation is valid.
- `Kleene.NaturalDeduction.Judgement.valid_of_derivableIn`: a derivable judgement is valid.

## References

- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene.NaturalDeduction

open InferenceSystem

variable {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom} {Δ : Finset (Formula Atom)}

/-- Closes a case of the soundness proof for a rule acting on `A`, by cases on the value of `A`. -/
local macro "value_cases" v:ident A:ident : tactic => `(tactic|
  (simp only [Judgement.satisfies_iff, Sequent.satisfies_insert, Finset.exists_mem_insert,
     Valuation.eval_not_eq_compl] at *
   cases hA : Valuation.eval $v $A <;> simp_all))

/-- Closes a case of the soundness proof for a rule acting on `A` and `B`, by cases on their
values. -/
local macro "value_cases" v:ident A:ident B:ident : tactic => `(tactic|
  (simp only [Judgement.satisfies_iff, Sequent.satisfies_insert, Finset.exists_mem_insert,
     Valuation.eval_and_eq_meet, Valuation.eval_or_eq_join,
     Valuation.eval_imp_eq_compl_join] at *
   cases hA : Valuation.eval $v $A <;> cases hB : Valuation.eval $v $B <;> simp_all))

/-- Soundness: the judgement of a derivation is valid. -/
theorem Derivation.valid (d : Derivation Γ Δ) : Judgement.Valid (Γ ⊢ Δ) := by
  intro v
  induction d with
  | @ass Γ Δ A hf hu ht =>
    cases h : v.eval A with
    | false => exact .inl ⟨_, hf, h⟩
    | unknown => exact .inl ⟨_, hu, h⟩
    | true => exact .inr ⟨_, ht, h⟩
  | @notI Γ Δ A _ ih => value_cases v A
  | @notEF Γ Δ A _ _ ih₁ ih₂ => value_cases v A
  | @notEU Γ Δ A _ _ ih₁ ih₂ => value_cases v A
  | @andI Γ Δ A B _ _ ih₁ ih₂ => value_cases v A B
  | @andEF Γ Δ A B _ _ ih₁ ih₂ => value_cases v A B
  | @andEU Γ Δ A B _ _ _ _ ih₁ ih₂ ih₃ ih₄ => value_cases v A B
  | @orI Γ Δ A B _ ih => value_cases v A B
  | @orEF Γ Δ A B _ _ _ ih₁ ih₂ ih₃ => value_cases v A B
  | @orEU Γ Δ A B _ _ _ _ ih₁ ih₂ ih₃ ih₄ => value_cases v A B
  | @impI Γ Δ A B _ ih => value_cases v A B
  | @impEF Γ Δ A B _ _ _ ih₁ ih₂ ih₃ => value_cases v A B
  | @impEU Γ Δ A B _ _ _ _ ih₁ ih₂ ih₃ ih₄ => value_cases v A B

/-- Soundness: a derivable judgement is valid. -/
theorem Judgement.valid_of_derivableIn (h : DerivableIn ND (Γ ⊢ Δ)) : Judgement.Valid (Γ ⊢ Δ) :=
  let ⟨d⟩ := h
  d.valid

end Cslib.Logic.Kleene.NaturalDeduction
