/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Ebl2027.Logics.Kleene.SignedFormula
public import Cslib.Foundations.Logic.InferenceSystem.Defs

/-! # A three-sided sequent calculus for Kleene's strong three-valued logic

The sequent calculus for Kleene's strong three-valued logic (K3) of [Multlog2024], Section 3.

A sequent of [Multlog2024] is a triple `Γ_f | Γ_* | Γ_t` of finite sequences of formulas, one for
each truth value. Here a sequent is a finite set of signed formulas (`Kleene.SignedFormula`),
pairs of a truth value and a formula: the component `Γ_v` consists of the formulas signed with
`v`. A valuation satisfies a sequent when some signed formula `(s, A)` in it has `A` evaluating to
`s`.

## Main definitions

- `Kleene.Sequent`: sequents, finite sets of signed formulas.
- `Kleene.Sequent.Satisfies`, `Kleene.Sequent.Valid`: satisfaction by a valuation, and validity.
- `Kleene.Derivation`: derivations in the sequent calculus, including the cut rule.
- `Kleene.Derivation.CutFree`: the derivations in which the cut rule is not used.
- `Kleene.SC`: the sequent calculus as an inference system on sequents.

## Main results

- `Kleene.Sequent.satisfies_andF_iff` and friends: each logical rule is sound and invertible,
  valuation by valuation: the conclusion is satisfied if and only if every premise is.

## Implementation notes

The calculus differs from Definition 10 of [Multlog2024] in that sequents are finite sets, so
there are no exchange and contraction rules. Weakening is the rule `Derivation.weak`, which passes
to any superset.

Satisfaction and validity of a sequent are those of a finite set of signed formulas
(`Kleene.Sequent.satisfies_iff_signed`, `Kleene.Sequent.valid_iff_signed`). They are defined
separately because sequents need not remain finite sets, whereas the assumptions of natural
deduction do.

Constructors of `Derivation` are named by connective and sign: `andU` is the rule `∧:*`.

## Notation

The notation `𝐟`, `𝐮`, `𝐭` and `Γ ⨾ s ∶ A` is that of signed formulas.

## References

- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
- [BaazFermullerZach1993] M. Baaz, C. G. Fermüller, R. Zach, *Elimination of cuts in first-order
  finite-valued logics*.
- [Zach1993] R. Zach, *Proof theory of finite-valued logics*.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene

open scoped Value
open InferenceSystem

variable {Atom : Type u} [DecidableEq Atom]

/-! ### Sequents -/

/-- A sequent is a finite set of signed formulas. -/
abbrev Sequent (Atom : Type u) := Finset (SignedFormula Atom)

/-- A valuation satisfies a sequent when some signed formula `(s, A)` in it has `A` evaluating
to `s`. -/
def Sequent.Satisfies (v : Valuation Atom) (Γ : Sequent Atom) : Prop :=
  ∃ p ∈ Γ, v.eval p.2 = p.1

/-- A sequent is valid when every valuation satisfies it. -/
def Sequent.Valid (Γ : Sequent Atom) : Prop := ∀ v : Valuation Atom, Sequent.Satisfies v Γ

namespace Sequent

variable {v : Valuation Atom} {Γ Δ : Sequent Atom} {s : Value} {A B : Formula Atom}

omit [DecidableEq Atom] in
/-- Satisfaction of a sequent is satisfaction of its finite set of signed formulas. -/
theorem satisfies_iff_signed : Satisfies v Γ ↔ Signed.Satisfies v Γ := Iff.rfl

omit [DecidableEq Atom] in
/-- Validity of a sequent is validity of its finite set of signed formulas. -/
theorem valid_iff_signed : Valid Γ ↔ Signed.Valid Γ := Iff.rfl

omit [DecidableEq Atom] in
theorem Satisfies.mono (h : Satisfies v Γ) (hsub : Γ ⊆ Δ) : Satisfies v Δ :=
  let ⟨p, hp, hv⟩ := h
  ⟨p, hsub hp, hv⟩

omit [DecidableEq Atom] in
theorem Valid.mono (h : Valid Γ) (hsub : Γ ⊆ Δ) : Valid Δ := fun v => (h v).mono hsub

omit [DecidableEq Atom] in
@[simp]
theorem satisfies_singleton : Satisfies v {(s, A)} ↔ v.eval A = s := by
  simp [Satisfies]

@[simp]
theorem satisfies_insert : Satisfies v (Γ ⨾ s ∶ A) ↔ v.eval A = s ∨ Satisfies v Γ := by
  simp [Satisfies]

@[simp]
theorem satisfies_union : Satisfies v (Γ ∪ Δ) ↔ Satisfies v Γ ∨ Satisfies v Δ := by
  simp [Satisfies, or_and_right, exists_or]

/-! ### Soundness and invertibility of the logical rules

For each logical rule, a valuation satisfies the conclusion if and only if it satisfies every
premise. -/

/-- Decides a statement relating the satisfaction of sequents built by inserting signed formulas
over `A` and `B` into `Γ`, by cases on the values of `A` and `B`. -/
local macro "value_cases" v:ident Γ:ident A:ident B:ident : tactic => `(tactic|
  (simp only [satisfies_insert, Valuation.eval_and, Valuation.eval_or, Valuation.eval_imp]
   by_cases hΓ : Satisfies $v $Γ <;> cases hA : Valuation.eval $v $A <;>
     cases hB : Valuation.eval $v $B <;> simp [hΓ]))

theorem satisfies_notF_iff : Satisfies v (Γ ⨾ 𝐟 ∶ ¬ A) ↔
    Satisfies v (Γ ⨾ 𝐭 ∶ A) := by
  simp

theorem satisfies_notU_iff : Satisfies v (Γ ⨾ 𝐮 ∶ ¬ A) ↔
    Satisfies v (Γ ⨾ 𝐮 ∶ A) := by
  simp only [satisfies_insert, Valuation.eval_not]
  by_cases hΓ : Satisfies v Γ <;> cases hA : Valuation.eval v A <;> simp [hΓ]

theorem satisfies_notT_iff : Satisfies v (Γ ⨾ 𝐭 ∶ ¬ A) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ A) := by
  simp

theorem satisfies_andF_iff : Satisfies v (Γ ⨾ 𝐟 ∶ A ∧ B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ A ⨾ 𝐟 ∶ B) := by
  value_cases v Γ A B

theorem satisfies_andU_iff : Satisfies v (Γ ⨾ 𝐮 ∶ A ∧ B) ↔
    Satisfies v (Γ ⨾ 𝐮 ∶ B ⨾ 𝐭 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_andT_iff : Satisfies v (Γ ⨾ 𝐭 ∶ A ∧ B) ↔
    Satisfies v (Γ ⨾ 𝐭 ∶ B) ∧ Satisfies v (Γ ⨾ 𝐭 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_orF_iff : Satisfies v (Γ ⨾ 𝐟 ∶ A ∨ B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ B) ∧ Satisfies v (Γ ⨾ 𝐟 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_orU_iff : Satisfies v (Γ ⨾ 𝐮 ∶ A ∨ B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ B ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐟 ∶ A ⨾ 𝐮 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_orT_iff : Satisfies v (Γ ⨾ 𝐭 ∶ A ∨ B) ↔
    Satisfies v (Γ ⨾ 𝐭 ∶ A ⨾ 𝐭 ∶ B) := by
  value_cases v Γ A B

theorem satisfies_impF_iff : Satisfies v (Γ ⨾ 𝐟 ∶ A → B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ B) ∧ Satisfies v (Γ ⨾ 𝐭 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_impU_iff : Satisfies v (Γ ⨾ 𝐮 ∶ A → B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ B ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_impT_iff : Satisfies v (Γ ⨾ 𝐭 ∶ A → B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ A ⨾ 𝐭 ∶ B) := by
  value_cases v Γ A B

end Sequent

/-! ### Derivations -/

/-- A derivation of a sequent in the sequent calculus for K3 of [Multlog2024], Definition 10.

The logical rules are named by connective and sign, so that `andU` is the rule `∧:*`. -/
inductive Derivation : Sequent Atom → Type u where
  /-- Axiom: a proposition under all three signs. -/
  | ax (A : Formula Atom) : Derivation {(𝐟, A), (𝐮, A), (𝐭, A)}
  /-- Weakening. -/
  | weak {Γ Δ : Sequent Atom} (h : Γ ⊆ Δ) : Derivation Γ → Derivation Δ
  /-- Cut on a proposition under two distinct signs. -/
  | cut {Γ Δ : Sequent Atom} {s t : Value} (A : Formula Atom) (h : s ≠ t) :
      Derivation (Γ ⨾ s ∶ A) → Derivation (Δ ⨾ t ∶ A) → Derivation (Γ ∪ Δ)
  /-- The rule `¬:f`. -/
  | notF {Γ : Sequent Atom} {A : Formula Atom} :
      Derivation (Γ ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐟 ∶ ¬ A)
  /-- The rule `¬:*`. -/
  | notU {Γ : Sequent Atom} {A : Formula Atom} :
      Derivation (Γ ⨾ 𝐮 ∶ A) →
      Derivation (Γ ⨾ 𝐮 ∶ ¬ A)
  /-- The rule `¬:t`. -/
  | notT {Γ : Sequent Atom} {A : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ A) →
      Derivation (Γ ⨾ 𝐭 ∶ ¬ A)
  /-- The rule `∧:f`. -/
  | andF {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ A ⨾ 𝐟 ∶ B) →
      Derivation (Γ ⨾ 𝐟 ∶ A ∧ B)
  /-- The rule `∧:*`. -/
  | andU {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐮 ∶ B ⨾ 𝐭 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐮 ∶ A ∧ B)
  /-- The rule `∧:t`. -/
  | andT {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐭 ∶ B) → Derivation (Γ ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐭 ∶ A ∧ B)
  /-- The rule `∨:f`. -/
  | orF {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ B) → Derivation (Γ ⨾ 𝐟 ∶ A) →
      Derivation (Γ ⨾ 𝐟 ∶ A ∨ B)
  /-- The rule `∨:*`. -/
  | orU {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ B ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐟 ∶ A ⨾ 𝐮 ∶ A) →
      Derivation (Γ ⨾ 𝐮 ∶ A ∨ B)
  /-- The rule `∨:t`. -/
  | orT {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐭 ∶ A ⨾ 𝐭 ∶ B) →
      Derivation (Γ ⨾ 𝐭 ∶ A ∨ B)
  /-- The rule `→:f`. -/
  | impF {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ B) → Derivation (Γ ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐟 ∶ A → B)
  /-- The rule `→:*`. -/
  | impU {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ B ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐮 ∶ A → B)
  /-- The rule `→:t`. -/
  | impT {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ A ⨾ 𝐭 ∶ B) →
      Derivation (Γ ⨾ 𝐭 ∶ A → B)

/-- Type tag for the sequent calculus for K3. -/
opaque SC : Type := Empty

/-- The sequent calculus for K3 as an inference system on sequents. -/
instance : InferenceSystem SC (Sequent Atom) where
  derivation Γ := Derivation Γ

namespace Derivation

variable {Γ : Sequent Atom} {A B : Formula Atom}

/-- A derivation is cut-free when the cut rule is not used in it. -/
def CutFree : {Γ : Sequent Atom} → Derivation Γ → Prop
  | _, ax _ => True
  | _, weak _ d => d.CutFree
  | _, cut _ _ _ _ => False
  | _, notF d => d.CutFree
  | _, notU d => d.CutFree
  | _, notT d => d.CutFree
  | _, andF d => d.CutFree
  | _, andU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, andT d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, orF d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, orU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, orT d => d.CutFree
  | _, impF d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, impU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, impT d => d.CutFree

end Derivation

end Cslib.Logic.Kleene
