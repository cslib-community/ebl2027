/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Cslib.Logics.Kleene.Basic
public import Cslib.Logics.Propositional.Defs

/-! # Kleene semantics for propositional logic

Propositions of CSLib's propositional logic (`PL.Proposition`) are evaluated in `Kleene.Value` by
the strong truth tables of Kleene's three-valued logic (K3) [Kleene1952]: the falsum `⊥` is
`false`, conjunction is the meet `⊓`, disjunction is the join `⊔`, and `A → B` has the value
`aᶜ ⊔ b`, where `a` and `b` are the values of `A` and `B`. Negation is the defined connective
`¬A := A → ⊥`, and since `aᶜ ⊔ false = aᶜ` it is evaluated as the complement.

These are the truth tables of Definition 2 of [Multlog2024], which has a primitive negation and
no falsum.

## Implementation notes

This file is a temporary copy of the part of
[CSLib PR #1156](https://github.com/leanprover/cslib/pull/1156) that the sequent calculus needs,
under the same names. Once that PR is merged and the CSLib dependency is bumped past it, delete
this file and import `Cslib.Logics.Kleene.Semantics` instead.

In that PR, `Kleene.Satisfies` is the derivation of a judgement `K3[v ⊨ A]` and `Kleene.Entails`
is an instance of the general semantic consequence of
[CSLib PR #1216](https://github.com/leanprover/cslib/pull/1216). Here both are defined directly,
with the same names, types and meaning, so as not to copy that framework as well.

## Main definitions

- `Kleene.Valuation`: valuations of atoms in `Kleene.Value`.
- `Kleene.Valuation.eval`: evaluation of a proposition under a valuation.
- `Kleene.Satisfies`: satisfaction of a proposition by a valuation.
- `Kleene.Entails`: consequence, from a set of premises.

## References

- [Kleene1952] S. C. Kleene, *Introduction to Metamathematics*, §64.
- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene

open scoped Value

variable {Atom : Type u}

/-- A formulas of the Kleene logic. -/
inductive Formula (Atom : Type u) : Type u where
  /-- Atomic formula. -/
  | atom (x : Atom)
  /-- Negation. -/
  | not (A : Formula Atom)
  /-- Conjunction. -/
  | and (A B : Formula Atom)
  /-- Disjunction. -/
  | or (A B : Formula Atom)
  /-- Implication. -/
  | imp (A B : Formula Atom)
deriving DecidableEq

instance : HasNot (Formula Atom) := ⟨.not⟩
instance : HasAnd (Formula Atom) := ⟨.and⟩
instance : HasOr (Formula Atom) := ⟨.or⟩
instance : HasImp (Formula Atom) := ⟨.imp⟩

/-- Truth-table for `not`. -/
def Value.not : Value → Value
  | false   => true
  | unknown => unknown
  | true    => false

/-- Truth-table for `and`. -/
def Value.and : Value → Value → Value
  | false,   false   => false
  | false,   unknown => false
  | false,   true    => false
  | unknown, false   => false
  | unknown, unknown => unknown
  | unknown, true    => unknown
  | true,    false   => false
  | true,    unknown => unknown
  | true,    true    => true

/-- Truth-table for `or`. -/
def Value.or : Value → Value → Value
  | false,   false   => false
  | false,   unknown => unknown
  | false,   true    => true
  | unknown, false   => unknown
  | unknown, unknown => unknown
  | unknown, true    => true
  | true,    false   => true
  | true,    unknown => true
  | true,    true    => true

/-- Truth-table for `imp`. -/
def Value.imp : Value → Value → Value
  | false,   false   => true
  | false,   unknown => true
  | false,   true    => true
  | unknown, false   => unknown
  | unknown, unknown => unknown
  | unknown, true    => true
  | true,    false   => false
  | true,    unknown => unknown
  | true,    true    => true

/-- A valuation assigns a truth value to each atom. -/
abbrev Valuation (Atom : Type u) := Atom → Value

/-- Evaluation of a formula under a valuation, by the truth tables of the connectives. -/
def Valuation.eval (v : Valuation Atom) : Formula Atom → Value
  | .atom x  => v x
  | .not A   => (v.eval A)ᶜ
  | .and A B => (v.eval A) ⊓ (v.eval B)
  | .or A B  => (v.eval A) ⊔ (v.eval B)
  | .imp A B => (v.eval A)ᶜ ⊔ (v.eval B)

@[simp, scoped grind =]
theorem Valuation.eval_atom (v : Valuation Atom) (p : Atom) :
    v.eval (.atom p) = v p := rfl

@[simp, scoped grind =]
theorem Valuation.eval_not (v : Valuation Atom) (A : Formula Atom) :
    v.eval (¬ A) = (v.eval A)ᶜ := rfl

@[simp, scoped grind =]
theorem Valuation.eval_and (v : Valuation Atom) (A B : Formula Atom) :
    v.eval (A ∧ B) = v.eval A ⊓ v.eval B := rfl

@[simp, scoped grind =]
theorem Valuation.eval_or (v : Valuation Atom) (A B : Formula Atom) :
    v.eval (A ∨ B) = v.eval A ⊔ v.eval B := rfl

@[simp, scoped grind =]
theorem Valuation.eval_imp (v : Valuation Atom) (A B : Formula Atom) :
    v.eval (A → B) = (v.eval A)ᶜ ⊔ v.eval B := rfl

theorem Valuation.eval_not' (v : Valuation Atom) (A : Formula Atom) :
    v.eval (¬ A) = (v.eval A).not := by
  rw [eval_not]; cases v.eval A <;> rfl

theorem Valuation.eval_and' (v : Valuation Atom) (A B : Formula Atom) :
    v.eval (A ∧ B) = (v.eval A).and (v.eval B) := by
  rw [eval_and]; cases v.eval A <;> cases v.eval B <;> rfl

theorem Valuation.eval_or' (v : Valuation Atom) (A B : Formula Atom) :
    v.eval (A ∨ B) = (v.eval A).or (v.eval B) := by
  rw [eval_or]; cases v.eval A <;> cases v.eval B <;> rfl

theorem Valuation.eval_imp' (v : Valuation Atom) (A B : Formula Atom) :
    v.eval (A → B) = (v.eval A).imp (v.eval B) := by
  rw [eval_imp]; cases v.eval A <;> cases v.eval B <;> rfl

/-! ### Satisfaction and consequence -/

/-- `Satisfies v A` means that `A` evaluates to `true` under the valuation `v`. -/
def Satisfies (v : Valuation Atom) (A : Formula Atom) : Prop := v.eval A = .true

theorem satisfies_iff {v : Valuation Atom} {A : Formula Atom} :
    Satisfies v A ↔ v.eval A = .true := Iff.rfl

/-- `Tautology A` means that `A` evaluates to `true` under any valuation. -/
def Tautology (A : Formula Atom) : Prop :=
  ∀ v : Valuation Atom, v.eval A = .true

/-- The strong Kleene logic has no tautologies. -/
theorem not_tautology (A : Formula Atom) : ¬ Tautology A := by
  unfold Tautology
  have h : Valuation.eval (fun _ ↦ .unknown) A = .unknown := by
    induction A <;> simp_all [Valuation.eval]
  intro contra; have := h ▸ contra _; contradiction

/-- Consequence: every valuation satisfying all the premises satisfies the conclusion. -/
def Entails (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ v : Valuation Atom, (∀ B ∈ Γ, Satisfies v B) → Satisfies v A

theorem entails_iff {Γ : Set (Formula Atom)} {A : Formula Atom} :
    Entails Γ A ↔ ∀ v : Valuation Atom, (∀ B ∈ Γ, v.eval B = .true) → v.eval A = .true :=
  Iff.rfl

theorem entails_and_left (A B : Formula Atom) : Entails {A ∧ B} A := by
  simp [Entails, Satisfies]; grind

theorem entails_and_right (A B : Formula Atom) : Entails {A ∧ B} B := by
  simp [Entails, Satisfies]

theorem entails_self_and (A : Formula Atom) : Entails {A} (A ∧ A) := by
  simp [Entails, Satisfies]

theorem entails_self_or (A : Formula Atom) : Entails {A} (A ∨ A) := by
  simp [Entails, Satisfies]

/-- Equivalence: consequence in both directions. -/
def Equiv (A B : Formula Atom) : Prop :=
  Entails {A} B ∧ Entails {B} A

theorem equiv_imp (A B : Formula Atom) : Equiv (A → B) (¬A ∨ B) := by
  constructor <;> simp [Entails, Satisfies]

end Cslib.Logic.Kleene
