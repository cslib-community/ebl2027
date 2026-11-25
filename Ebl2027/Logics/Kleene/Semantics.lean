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

/-- A valuation assigns a truth value to each atom. -/
abbrev Valuation (Atom : Type u) := Atom → Value

/-- Evaluation of a proposition under a valuation: the falsum as `false`, conjunction as meet,
disjunction as join, and `A → B` as the join of the complement of `A` with `B`. -/
def Valuation.eval (v : Valuation Atom) : PL.Proposition Atom → Value
  | .atom p => v p
  | .falsum => .false
  | .and A B => v.eval A ⊓ v.eval B
  | .or A B => v.eval A ⊔ v.eval B
  | .imp A B => (v.eval A)ᶜ ⊔ v.eval B

@[simp, scoped grind =]
theorem Valuation.eval_atom (v : Valuation Atom) (p : Atom) : v.eval (.atom p) = v p := rfl

@[simp, scoped grind =]
theorem Valuation.eval_bot (v : Valuation Atom) : v.eval ⊥ = .false := rfl

@[simp, scoped grind =]
theorem Valuation.eval_and (v : Valuation Atom) (A B : PL.Proposition Atom) :
    v.eval (A ∧ B) = v.eval A ⊓ v.eval B := rfl

@[simp, scoped grind =]
theorem Valuation.eval_or (v : Valuation Atom) (A B : PL.Proposition Atom) :
    v.eval (A ∨ B) = v.eval A ⊔ v.eval B := rfl

@[simp, scoped grind =]
theorem Valuation.eval_imp (v : Valuation Atom) (A B : PL.Proposition Atom) :
    v.eval (A → B) = (v.eval A)ᶜ ⊔ v.eval B := rfl

/-- The defined negation `¬A := A → ⊥` is evaluated as the complement. -/
@[simp, scoped grind =]
theorem Valuation.eval_not (v : Valuation Atom) (A : PL.Proposition Atom) :
    v.eval (¬A) = (v.eval A)ᶜ := Value.sup_false _

/-! ### Satisfaction and consequence -/

/-- `Satisfies v A` means that `A` evaluates to `true` under the valuation `v`. -/
def Satisfies (v : Valuation Atom) (A : PL.Proposition Atom) : Prop := v.eval A = .true

theorem satisfies_iff {v : Valuation Atom} {A : PL.Proposition Atom} :
    Satisfies v A ↔ v.eval A = .true := Iff.rfl

/-- Consequence: every valuation satisfying all the premises satisfies the conclusion. -/
def Entails (Γ : Set (PL.Proposition Atom)) (A : PL.Proposition Atom) : Prop :=
  ∀ v : Valuation Atom, (∀ B ∈ Γ, Satisfies v B) → Satisfies v A

theorem entails_iff {Γ : Set (PL.Proposition Atom)} {A : PL.Proposition Atom} :
    Entails Γ A ↔ ∀ v : Valuation Atom, (∀ B ∈ Γ, v.eval B = .true) → v.eval A = .true :=
  Iff.rfl

end Cslib.Logic.Kleene
