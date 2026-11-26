/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Ebl2027.Logics.Kleene.Semantics
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi

/-! # Signed formulas for Kleene's strong three-valued logic

A *signed formula* is a pair of a truth value and a formula. The proof systems of [Multlog2024]
for Kleene's strong three-valued logic (K3) act on collections of signed formulas: the sequents of
the sequent calculus, and the assumptions of natural deduction. This file has what they share: the
semantics of a finite set of signed formulas, and the decision of its validity by truth tables.

A valuation satisfies a finite set of signed formulas when some signed formula `(s, A)` in it has
`A` evaluating to `s`. The set is read disjunctively, as a sequent is.

Validity is decidable: the value of a formula depends only on the values of the atoms occurring
in it, so it is enough to consider the finitely many assignments of truth values to the atoms
occurring in the set.

## Main definitions

- `Kleene.SignedFormula`: signed formulas.
- `Kleene.Signed.Satisfies`, `Kleene.Signed.Valid`: satisfaction of a finite set of signed
  formulas by a valuation, and validity.
- `Kleene.Formula.atoms`, `Kleene.Signed.atoms`: the atoms occurring in a formula, and in a finite
  set of signed formulas.
- `Kleene.Signed.extend`: the valuation extending an assignment to the atoms of a finite set of
  signed formulas.
- `Kleene.Signed.ofEntailment`: the set `[f,*: Δ], [t: A]` expressing that the finite set of
  premises `Δ` entails `A`.

## Main results

- `Kleene.Valuation.eval_congr`: valuations agreeing on the atoms of a formula give it the same
  value.
- `Kleene.Signed.valid_iff_forall_extend`: a finite set of signed formulas is valid if and only if
  every assignment to its atoms satisfies it.
- `Decidable (Kleene.Signed.Valid Γ)`: validity is decidable.
- `Kleene.Signed.valid_ofEntailment_iff`: `Δ` entails `A` if and only if `[f,*: Δ], [t: A]` is
  valid ([Multlog2024], Proposition 9).
- `Decidable (Kleene.Entails ↑Δ A)`: consequence from finitely many premises is decidable.

## Notation

- `𝐟`, `𝐮`, `𝐭`: the signs `Value.false`, `Value.unknown` and `Value.true`, written `f`, `*` and
  `t` in [Multlog2024].
- `Γ ⨾ s ∶ A`: the finite set `Γ` extended by `A` signed with `s`, written `Γ, [s: A]` in
  [Multlog2024]. The notation associates to the left, so that `Γ ⨾ 𝐮 ∶ B ⨾ 𝐭 ∶ B` is
  `Γ, [*,t: B]`. The sequent calculus uses the same notation for sequents.

## References

- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene

variable {Atom : Type u} [DecidableEq Atom]

/-- A signed formula: a formula together with a truth value. -/
abbrev SignedFormula (Atom : Type u) := Value × Formula Atom

scoped notation "𝐟" => Value.false
scoped notation "𝐮" => Value.unknown
scoped notation "𝐭" => Value.true

/-- `Γ ⨾ s ∶ A` is the finite set `Γ` of signed formulas extended by the formula `A` signed with
`s`. It is written `Γ, [s: A]` in [Multlog2024].

The sequent calculus has the same notation for sequents, which are lists. The type ascription
keeps the two apart. -/
scoped notation:15 Γ:15 " ⨾ " s:max " ∶ " A:16 => insert (s, A) (Γ : Finset _)

/-- Displays `insert (s, A) Γ` as `Γ ⨾ s ∶ A`. The notation does not do so itself, because of
its type ascription. -/
@[scoped app_unexpander Insert.insert]
meta def unexpandInsertSigned : Lean.PrettyPrinter.Unexpander
  | `($_ ($s, $A) $Γ) => `($Γ ⨾ $s ∶ $A)
  | _ => throw ()

/-! ### Satisfaction and validity -/

/-- A valuation satisfies a finite set of signed formulas when some signed formula `(s, A)` in it
has `A` evaluating to `s`. -/
def Signed.Satisfies (v : Valuation Atom) (Γ : Finset (SignedFormula Atom)) : Prop :=
  ∃ p ∈ Γ, v.eval p.2 = p.1

/-- A finite set of signed formulas is valid when every valuation satisfies it. -/
def Signed.Valid (Γ : Finset (SignedFormula Atom)) : Prop :=
  ∀ v : Valuation Atom, Signed.Satisfies v Γ

namespace Signed

variable {v w : Valuation Atom} {Γ Δ : Finset (SignedFormula Atom)} {s : Value}
  {A : Formula Atom}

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

end Signed

/-! ### Decidability -/

/-- The atoms occurring in a formula. -/
def Formula.atoms : Formula Atom → Finset Atom
  | .atom x => {x}
  | .not A => A.atoms
  | .and A B => A.atoms ∪ B.atoms
  | .or A B => A.atoms ∪ B.atoms
  | .imp A B => A.atoms ∪ B.atoms

/-- Valuations that agree on the atoms of a formula give it the same value. -/
theorem Valuation.eval_congr {v w : Valuation Atom} {A : Formula Atom}
    (h : ∀ x ∈ A.atoms, v x = w x) : v.eval A = w.eval A := by
  induction A with
  | atom x => exact h x (by simp [Formula.atoms])
  | not A ihA =>
    simp only [Valuation.eval]
    rw [ihA fun x hx => h x (by simp [Formula.atoms, hx])]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Valuation.eval]
    rw [ihA fun x hx => h x (by simp [Formula.atoms, hx]),
      ihB fun x hx => h x (by simp [Formula.atoms, hx])]

namespace Signed

variable {v w : Valuation Atom} {Γ : Finset (SignedFormula Atom)}

/-- The atoms occurring in a finite set of signed formulas. -/
def atoms (Γ : Finset (SignedFormula Atom)) : Finset Atom := Γ.biUnion fun p => p.2.atoms

/-- Valuations that agree on the atoms of a finite set of signed formulas satisfy it alike. -/
theorem satisfies_congr (h : ∀ x ∈ atoms Γ, v x = w x) : Satisfies v Γ ↔ Satisfies w Γ := by
  have key (p : SignedFormula Atom) (hp : p ∈ Γ) : v.eval p.2 = w.eval p.2 :=
    Valuation.eval_congr fun x hx => h x (Finset.mem_biUnion.2 ⟨p, hp, hx⟩)
  exact ⟨fun ⟨p, hp, hv⟩ => ⟨p, hp, key p hp ▸ hv⟩,
    fun ⟨p, hp, hv⟩ => ⟨p, hp, (key p hp).symm ▸ hv⟩⟩

/-- The valuation that extends an assignment of truth values to the atoms of a finite set of
signed formulas, taking the value `unknown` on every other atom. -/
def extend (Γ : Finset (SignedFormula Atom)) (f : {x // x ∈ atoms Γ} → Value) : Valuation Atom :=
  fun x => if h : x ∈ atoms Γ then f ⟨x, h⟩ else .unknown

/-- A finite set of signed formulas is valid if and only if every assignment to its atoms
satisfies it. -/
theorem valid_iff_forall_extend :
    Valid Γ ↔ ∀ f : {x // x ∈ atoms Γ} → Value, Satisfies (extend Γ f) Γ := by
  refine ⟨fun h f => h _, fun h v => ?_⟩
  refine (satisfies_congr fun x hx => ?_).1 (h fun x => v x)
  simp [extend, hx]

instance : Decidable (Satisfies v Γ) := inferInstanceAs (Decidable (∃ p ∈ Γ, v.eval p.2 = p.1))

/-- Validity of a finite set of signed formulas is decidable. -/
instance : Decidable (Valid Γ) := decidable_of_iff _ valid_iff_forall_extend.symm

end Signed

/-! ### Entailment -/

namespace Signed

variable {Δ : Finset (Formula Atom)} {A : Formula Atom}

/-- The finite set `[f,*: Δ], [t: A]` of signed formulas: each premise in `Δ` signed with `false`
and with `unknown`, and the conclusion `A` signed with `true`. -/
def ofEntailment (Δ : Finset (Formula Atom)) (A : Formula Atom) : Finset (SignedFormula Atom) :=
  insert (.true, A) (Δ.image (Prod.mk .false) ∪ Δ.image (Prod.mk .unknown))

/-- `Δ` entails `A` if and only if `[f,*: Δ], [t: A]` is valid ([Multlog2024], Proposition 9). -/
theorem valid_ofEntailment_iff : Valid (ofEntailment Δ A) ↔ Entails (↑Δ) A := by
  change _ ↔ ∀ v : Valuation Atom, (∀ B ∈ Δ, v.eval B = .true) → v.eval A = .true
  constructor
  · intro h v hΔ
    obtain ⟨p, hp, hv⟩ := h v
    simp only [ofEntailment, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with rfl | ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩
    · exact hv
    · simp [hΔ B hB] at hv
    · simp [hΔ B hB] at hv
  · intro h v
    by_cases hΔ : ∀ B ∈ Δ, v.eval B = .true
    · exact ⟨(.true, A), by simp [ofEntailment], h v hΔ⟩
    · push Not at hΔ
      obtain ⟨B, hB, hne⟩ := hΔ
      refine ⟨(v.eval B, B), ?_, rfl⟩
      cases hv : v.eval B <;> simp_all [ofEntailment]

end Signed

/-- Consequence from finitely many premises is decidable. -/
instance (Δ : Finset (Formula Atom)) (A : Formula Atom) :
    Decidable (Entails (↑Δ) A) :=
  decidable_of_iff _ Signed.valid_ofEntailment_iff

end Cslib.Logic.Kleene
