/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Cslib.Logics.Kleene.Basic
public import Cslib.Logics.Propositional.Defs

/-! # Syntax and semantics of Strong Kleene logic (K3)

Formulas of Kleene's propositional logic (`Kleene.Formula`) are evaluated in `Kleene.Value` by the
strong truth tables of Kleene's three-valued logic (K3) [Kleene1952]: the negation is complement
`ᶜ`, `false`, conjunction is the meet `⊓`, disjunction is the join `⊔`, and `A → B` has the value
`aᶜ ⊔ b`, where `a` and `b` are the values of `A` and `B`.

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

- `Kleene.Formula`: formulas of Kleene logic.
- `Kleene.Valuation`: valuations of atoms in `Kleene.Value`.
- `Kleene.Valuation.eval`: evaluation of a formula under a valuation.
- `Kleene.Satisfies`: satisfaction of a formula by a valuation.
- `Kleene.Entails`: semantical consequence, from a set of premises.
- `Kleene.Equiv`': semantical equivalence of two formulas.

## References

- [Kleene1952] S. C. Kleene, *Introduction to Metamathematics*, §64.
- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
-/

@[expose] public section

universe u v

namespace Cslib.Logic.Kleene

variable {Atom : Type u} {Atom' : Type v}

/-- A formula of Kleene logic. -/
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

/-- Substitute atoms in a formula for a formula, possibly changing the atomic language. -/
def Formula.subst (s : Atom → Formula Atom') : Formula Atom → Formula Atom'
  | atom x  => s x
  | not A   => ¬ (A.subst s)
  | and A B => (A.subst s) ∧ (B.subst s)
  | or A B  => (A.subst s) ∨ (B.subst s)
  | imp A B => (A.subst s) → (B.subst s)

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

/-- Evaluation of a formula under a valuation, by the lattice operations on truth values. -/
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

/-- Evaluation of a formula under a valuation, by the truth-tables. -/
def Valuation.eval' (v : Valuation Atom) : Formula Atom → Value
  | .atom x  => v x
  | .not A   => (v.eval' A).not
  | .and A B => (v.eval' A).and (v.eval' B)
  | .or A B  => (v.eval' A).or (v.eval' B)
  | .imp A B => (v.eval' A).imp (v.eval' B)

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

theorem Valuation.eval_eq_eval' (v : Valuation Atom) (A : Formula Atom) :
    v.eval A = v.eval' A := by
  induction A with
  | atom x => rfl
  | not A hA => rw [eval', ← hA]; apply eval_not'
  | and A B hA hB => rw [eval', ← hA, ← hB]; apply eval_and'
  | or A B hA hB => rw [eval', ← hA, ← hB]; apply eval_or'
  | imp A B hA hB => rw [eval', ← hA, ← hB]; apply eval_imp'

theorem Valuation.eval_subst (w : Valuation Atom') (s : Atom → Formula Atom') (A : Formula Atom) :
    w.eval (A.subst s) = Valuation.eval (fun x ↦ w.eval (s x)) A := by
  induction A <;> simp_all [Formula.subst, Valuation.eval]

/-! ### Satisfaction and consequence -/

/-- `Satisfies v A` means that `A` evaluates to `true` under the valuation `v`. -/
def Satisfies (v : Valuation Atom) (A : Formula Atom) : Prop := v.eval A = .true

theorem satisfies_iff {v : Valuation Atom} {A : Formula Atom} :
    Satisfies v A ↔ v.eval A = .true := Iff.rfl

theorem satisfies_subst {v : Valuation Atom} {w : Valuation Atom'} {s : Atom → Formula Atom'}
    (h : ∀ x, w.eval (s x) = v x) (A : Formula Atom) :
    Satisfies w (A.subst s) ↔ Satisfies v A := by
  have hv : (fun x ↦ w.eval (s x)) = v := funext h
  rw [satisfies_iff, satisfies_iff, Valuation.eval_subst, hv]

/-- `Tautology A` means that `A` evaluates to `true` under any valuation. -/
def Tautology (A : Formula Atom) : Prop :=
  ∀ v : Valuation Atom, v.eval A = .true

/-- The Strong Kleene logic has no tautologies. -/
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

theorem entails_subst_of_entails
    {Γ : Set (Formula Atom)} {A : Formula Atom} (s : Atom → Formula Atom')
    (h : Entails Γ A) : Entails (Formula.subst s '' Γ) (A.subst s) := by
  intro w hw; rw [satisfies_iff, Valuation.eval_subst]
  apply h (fun x ↦ w.eval (s x)); intro _ hB
  rw [satisfies_iff, ← Valuation.eval_subst]
  apply hw _ ⟨_, hB, rfl⟩

theorem entails_and_left (A B : Formula Atom) : Entails {A ∧ B} A := by
  simp [Entails, Satisfies]; grind

theorem entails_and_right (A B : Formula Atom) : Entails {A ∧ B} B := by
  simp [Entails, Satisfies]

theorem entails_self_and (A : Formula Atom) : Entails {A} (A ∧ A) := by
  simp [Entails, Satisfies]

theorem entails_self_or (A : Formula Atom) : Entails {A} (A ∨ A) := by
  simp [Entails, Satisfies]

theorem entails_mp (A B : Formula Atom) : Entails {A, A → B} B := by
  simp [Entails, Satisfies]; grind

/-- Equivalence: consequence in both directions. -/
def Equiv (A B : Formula Atom) : Prop :=
  Entails {A} B ∧ Entails {B} A

theorem equiv_subst_of_equiv
    {A B : Formula Atom} (s : Atom → Formula Atom') (h : Equiv A B) :
    Equiv (A.subst s) (B.subst s) := by
  obtain ⟨hAB, hBA⟩ := h
  have hAB' := entails_subst_of_entails s hAB
  have hBA' := entails_subst_of_entails s hBA
  rw [Set.image_singleton] at hAB' hBA'
  exact ⟨hAB', hBA'⟩

theorem equiv_imp (A B : Formula Atom) : Equiv (A → B) (¬A ∨ B) := by
  constructor <;> simp [Entails, Satisfies]

end Cslib.Logic.Kleene
