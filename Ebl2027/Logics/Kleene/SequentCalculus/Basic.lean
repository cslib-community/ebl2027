/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Ebl2027.Logics.Kleene.Semantics
public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Mathlib.Data.Finset.Image

/-! # A three-sided sequent calculus for Kleene's strong three-valued logic

The sequent calculus for Kleene's strong three-valued logic (K3) of [Multlog2024], Section 3,
over CSLib's propositional logic (`PL.Proposition`).

A sequent of [Multlog2024] is a triple `Γ_f | Γ_* | Γ_t` of finite sequences of formulas, one for
each truth value. Here a sequent is a finite set of *signed formulas*, pairs of a truth value and
a proposition: the component `Γ_v` consists of the propositions signed with `v`. A valuation
satisfies a sequent when some signed formula `(s, A)` in it has `A` evaluating to `s`.

## Main definitions

- `Kleene.SignedFormula`, `Kleene.Sequent`: signed formulas, and finite sets of them.
- `Kleene.Sequent.Satisfies`, `Kleene.Sequent.Valid`: satisfaction by a valuation, and validity.
- `Kleene.Derivation`: derivations in the sequent calculus, including the cut rule.
- `Kleene.Derivation.CutFree`: the derivations in which the cut rule is not used.
- `Kleene.SC`: the sequent calculus as an inference system on sequents.
- `Kleene.Derivation.notF`, `Kleene.Derivation.notU`, `Kleene.Derivation.notT`: the rules of
  [Multlog2024] for negation, as derived rules.

## Main results

- `Kleene.Sequent.satisfies_andF_iff` and friends: each logical rule is sound and invertible,
  valuation by valuation: the conclusion is satisfied if and only if every premise is.

## Implementation notes

The calculus differs from Definition 10 of [Multlog2024] as follows.

- Sequents are finite sets, so there are no exchange and contraction rules. Weakening is the rule
  `Derivation.weak`, which passes to any superset.
- The language of [Multlog2024] has a primitive negation and no falsum. `PL.Proposition` has a
  falsum `⊥` and defines `¬A := A → ⊥`. The falsum has the axiom `Derivation.botF`; the rules of
  the general construction for `⊥` signed with `unknown` or `true` are instances of weakening.
  The three rules for negation are derived, without cut, from those for implication.

The sign `Value.false` is written `f` in [Multlog2024], `Value.unknown` is `*` and `Value.true`
is `t`. Constructors of `Derivation` are named by connective and sign: `andU` is the rule `∧:*`.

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

/-- A signed formula: a proposition together with a truth value. -/
abbrev SignedFormula (Atom : Type u) := Value × PL.Proposition Atom

/-- A sequent is a finite set of signed formulas. -/
abbrev Sequent (Atom : Type u) := Finset (SignedFormula Atom)

/-- A valuation satisfies a sequent when some signed formula `(s, A)` in it has `A` evaluating
to `s`. -/
def Sequent.Satisfies (v : Valuation Atom) (Γ : Sequent Atom) : Prop :=
  ∃ p ∈ Γ, v.eval p.2 = p.1

/-- A sequent is valid when every valuation satisfies it. -/
def Sequent.Valid (Γ : Sequent Atom) : Prop := ∀ v : Valuation Atom, Sequent.Satisfies v Γ

namespace Sequent

variable {v : Valuation Atom} {Γ Δ : Sequent Atom} {s : Value} {A B : PL.Proposition Atom}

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
theorem satisfies_insert : Satisfies v (insert (s, A) Γ) ↔ v.eval A = s ∨ Satisfies v Γ := by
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

theorem satisfies_andF_iff : Satisfies v (insert (.false, A ∧ B) Γ) ↔
    Satisfies v (insert (.false, A) (insert (.false, B) Γ)) := by
  value_cases v Γ A B

theorem satisfies_andU_iff : Satisfies v (insert (.unknown, A ∧ B) Γ) ↔
    Satisfies v (insert (.unknown, B) (insert (.true, B) Γ)) ∧
    Satisfies v (insert (.unknown, A) (insert (.unknown, B) Γ)) ∧
    Satisfies v (insert (.unknown, A) (insert (.true, A) Γ)) := by
  value_cases v Γ A B

theorem satisfies_andT_iff : Satisfies v (insert (.true, A ∧ B) Γ) ↔
    Satisfies v (insert (.true, B) Γ) ∧ Satisfies v (insert (.true, A) Γ) := by
  value_cases v Γ A B

theorem satisfies_orF_iff : Satisfies v (insert (.false, A ∨ B) Γ) ↔
    Satisfies v (insert (.false, B) Γ) ∧ Satisfies v (insert (.false, A) Γ) := by
  value_cases v Γ A B

theorem satisfies_orU_iff : Satisfies v (insert (.unknown, A ∨ B) Γ) ↔
    Satisfies v (insert (.false, B) (insert (.unknown, B) Γ)) ∧
    Satisfies v (insert (.unknown, A) (insert (.unknown, B) Γ)) ∧
    Satisfies v (insert (.false, A) (insert (.unknown, A) Γ)) := by
  value_cases v Γ A B

theorem satisfies_orT_iff : Satisfies v (insert (.true, A ∨ B) Γ) ↔
    Satisfies v (insert (.true, A) (insert (.true, B) Γ)) := by
  value_cases v Γ A B

theorem satisfies_impF_iff : Satisfies v (insert (.false, A → B) Γ) ↔
    Satisfies v (insert (.false, B) Γ) ∧ Satisfies v (insert (.true, A) Γ) := by
  value_cases v Γ A B

theorem satisfies_impU_iff : Satisfies v (insert (.unknown, A → B) Γ) ↔
    Satisfies v (insert (.false, B) (insert (.unknown, B) Γ)) ∧
    Satisfies v (insert (.unknown, A) (insert (.unknown, B) Γ)) ∧
    Satisfies v (insert (.unknown, A) (insert (.true, A) Γ)) := by
  value_cases v Γ A B

theorem satisfies_impT_iff : Satisfies v (insert (.true, A → B) Γ) ↔
    Satisfies v (insert (.false, A) (insert (.true, B) Γ)) := by
  value_cases v Γ A B

end Sequent

/-! ### Derivations -/

/-- A derivation of a sequent in the sequent calculus for K3 of [Multlog2024], Definition 10.

The logical rules are named by connective and sign, so that `andU` is the rule `∧:*`. -/
inductive Derivation : Sequent Atom → Type u where
  /-- Axiom: a proposition under all three signs. -/
  | ax (A : PL.Proposition Atom) : Derivation {(.false, A), (.unknown, A), (.true, A)}
  /-- Axiom: the falsum signed with `false`. -/
  | botF : Derivation {(.false, ⊥)}
  /-- Weakening. -/
  | weak {Γ Δ : Sequent Atom} (h : Γ ⊆ Δ) : Derivation Γ → Derivation Δ
  /-- Cut on a proposition under two distinct signs. -/
  | cut {Γ Δ : Sequent Atom} {s t : Value} (A : PL.Proposition Atom) (h : s ≠ t) :
      Derivation (insert (s, A) Γ) → Derivation (insert (t, A) Δ) → Derivation (Γ ∪ Δ)
  /-- The rule `∧:f`. -/
  | andF {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.false, A) (insert (.false, B) Γ)) →
      Derivation (insert (.false, A ∧ B) Γ)
  /-- The rule `∧:*`. -/
  | andU {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.unknown, B) (insert (.true, B) Γ)) →
      Derivation (insert (.unknown, A) (insert (.unknown, B) Γ)) →
      Derivation (insert (.unknown, A) (insert (.true, A) Γ)) →
      Derivation (insert (.unknown, A ∧ B) Γ)
  /-- The rule `∧:t`. -/
  | andT {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.true, B) Γ) → Derivation (insert (.true, A) Γ) →
      Derivation (insert (.true, A ∧ B) Γ)
  /-- The rule `∨:f`. -/
  | orF {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.false, B) Γ) → Derivation (insert (.false, A) Γ) →
      Derivation (insert (.false, A ∨ B) Γ)
  /-- The rule `∨:*`. -/
  | orU {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.false, B) (insert (.unknown, B) Γ)) →
      Derivation (insert (.unknown, A) (insert (.unknown, B) Γ)) →
      Derivation (insert (.false, A) (insert (.unknown, A) Γ)) →
      Derivation (insert (.unknown, A ∨ B) Γ)
  /-- The rule `∨:t`. -/
  | orT {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.true, A) (insert (.true, B) Γ)) →
      Derivation (insert (.true, A ∨ B) Γ)
  /-- The rule `→:f`. -/
  | impF {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.false, B) Γ) → Derivation (insert (.true, A) Γ) →
      Derivation (insert (.false, A → B) Γ)
  /-- The rule `→:*`. -/
  | impU {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.false, B) (insert (.unknown, B) Γ)) →
      Derivation (insert (.unknown, A) (insert (.unknown, B) Γ)) →
      Derivation (insert (.unknown, A) (insert (.true, A) Γ)) →
      Derivation (insert (.unknown, A → B) Γ)
  /-- The rule `→:t`. -/
  | impT {Γ : Sequent Atom} {A B : PL.Proposition Atom} :
      Derivation (insert (.false, A) (insert (.true, B) Γ)) →
      Derivation (insert (.true, A → B) Γ)

/-- Type tag for the sequent calculus for K3. -/
opaque SC : Type := Empty

/-- The sequent calculus for K3 as an inference system on sequents. -/
instance : InferenceSystem SC (Sequent Atom) where
  derivation Γ := Derivation Γ

namespace Derivation

variable {Γ : Sequent Atom} {A B : PL.Proposition Atom}

/-- A derivation is cut-free when the cut rule is not used in it. -/
def CutFree : {Γ : Sequent Atom} → Derivation Γ → Prop
  | _, ax _ => True
  | _, botF => True
  | _, weak _ d => d.CutFree
  | _, cut _ _ _ _ => False
  | _, andF d => d.CutFree
  | _, andU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, andT d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, orF d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, orU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, orT d => d.CutFree
  | _, impF d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, impU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, impT d => d.CutFree

/-! ### The rules for negation

The rules `¬:f`, `¬:*` and `¬:t` of [Multlog2024] are derived from the rules for implication,
since `¬A` is `A → ⊥`. -/

/-- The rule `¬:f`. -/
def notF (d : Derivation (insert (.true, A) Γ)) : Derivation (insert (.false, ¬A) Γ) :=
  impF (weak (by simp) botF) d

/-- The rule `¬:*`. -/
def notU (d : Derivation (insert (.unknown, A) Γ)) : Derivation (insert (.unknown, ¬A) Γ) :=
  impU (weak (by simp) botF)
    (weak (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) d)
    (weak (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) d)

/-- The rule `¬:t`. -/
def notT (d : Derivation (insert (.false, A) Γ)) : Derivation (insert (.true, ¬A) Γ) :=
  impT (weak (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) d)

theorem CutFree.notF {d : Derivation (insert (.true, A) Γ)} (h : d.CutFree) :
    (Derivation.notF d).CutFree := ⟨trivial, h⟩

theorem CutFree.notU {d : Derivation (insert (.unknown, A) Γ)} (h : d.CutFree) :
    (Derivation.notU d).CutFree := ⟨trivial, h, h⟩

theorem CutFree.notT {d : Derivation (insert (.false, A) Γ)} (h : d.CutFree) :
    (Derivation.notT d).CutFree := h

end Derivation

end Cslib.Logic.Kleene
