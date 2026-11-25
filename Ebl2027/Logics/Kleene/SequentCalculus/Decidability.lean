/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Ebl2027.Logics.Kleene.SequentCalculus.Completeness
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi

/-! # Decidability of the sequent calculus for K3

Validity of a sequent is decidable, by truth tables: the value of a proposition depends only on
the values of the atoms occurring in it, so it is enough to consider the finitely many assignments
of truth values to the atoms occurring in the sequent. By soundness and completeness, derivability
is decidable too.

## Main definitions

- `PL.Proposition.atoms`: the atoms occurring in a proposition.
- `Kleene.Sequent.atoms`: the atoms occurring in a sequent.
- `Kleene.Sequent.extend`: the valuation extending an assignment to the atoms of a sequent.

## Main results

- `Kleene.Valuation.eval_congr`: valuations agreeing on the atoms of a proposition give it the
  same value.
- `Kleene.Sequent.valid_iff_forall_extend`: a sequent is valid if and only if every assignment to
  its atoms satisfies it.
- `Decidable (Kleene.Sequent.Valid Γ)`, `Decidable (DerivableIn Kleene.SC Γ)`: validity and
  derivability are decidable.
- `Kleene.Sequent.decidableEntailment`: entailment from finitely many premises is decidable.
-/

@[expose] public section

universe u

namespace Cslib.Logic

variable {Atom : Type u} [DecidableEq Atom]

/-- The atoms occurring in a proposition. -/
def PL.Proposition.atoms : PL.Proposition Atom → Finset Atom
  | .atom x => {x}
  | .falsum => ∅
  | .and A B => A.atoms ∪ B.atoms
  | .or A B => A.atoms ∪ B.atoms
  | .imp A B => A.atoms ∪ B.atoms

namespace Kleene

open InferenceSystem

/-- Valuations that agree on the atoms of a proposition give it the same value. -/
theorem Valuation.eval_congr {v w : Valuation Atom} {A : PL.Proposition Atom}
    (h : ∀ x ∈ A.atoms, v x = w x) : v.eval A = w.eval A := by
  induction A with
  | atom x => exact h x (by simp [PL.Proposition.atoms])
  | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Valuation.eval]
    rw [ihA fun x hx => h x (by simp [PL.Proposition.atoms, hx]),
      ihB fun x hx => h x (by simp [PL.Proposition.atoms, hx])]

namespace Sequent

variable {Γ : Sequent Atom} {v w : Valuation Atom}

/-- The atoms occurring in a sequent. -/
def atoms (Γ : Sequent Atom) : Finset Atom := Γ.biUnion fun p => p.2.atoms

/-- Valuations that agree on the atoms of a sequent satisfy it alike. -/
theorem satisfies_congr (h : ∀ x ∈ Γ.atoms, v x = w x) : Satisfies v Γ ↔ Satisfies w Γ := by
  have key (p : SignedFormula Atom) (hp : p ∈ Γ) : v.eval p.2 = w.eval p.2 :=
    Valuation.eval_congr fun x hx => h x (Finset.mem_biUnion.2 ⟨p, hp, hx⟩)
  exact ⟨fun ⟨p, hp, hv⟩ => ⟨p, hp, key p hp ▸ hv⟩,
    fun ⟨p, hp, hv⟩ => ⟨p, hp, (key p hp).symm ▸ hv⟩⟩

/-- The valuation that extends an assignment of truth values to the atoms of a sequent, taking the
value `unknown` on every other atom. -/
def extend (Γ : Sequent Atom) (f : {x // x ∈ Γ.atoms} → Value) : Valuation Atom :=
  fun x => if h : x ∈ Γ.atoms then f ⟨x, h⟩ else .unknown

/-- A sequent is valid if and only if every assignment to its atoms satisfies it. -/
theorem valid_iff_forall_extend :
    Valid Γ ↔ ∀ f : {x // x ∈ Γ.atoms} → Value, Satisfies (Γ.extend f) Γ := by
  refine ⟨fun h f => h _, fun h v => ?_⟩
  refine (satisfies_congr fun x hx => ?_).1 (h fun x => v x)
  simp [extend, hx]

instance : Decidable (Satisfies v Γ) := inferInstanceAs (Decidable (∃ p ∈ Γ, v.eval p.2 = p.1))

/-- Validity of a sequent is decidable. -/
instance : Decidable (Valid Γ) := decidable_of_iff _ valid_iff_forall_extend.symm

/-- Derivability of a sequent is decidable. -/
instance : Decidable (DerivableIn SC Γ) := decidable_of_iff _ derivableIn_iff_valid.symm

/-- Entailment from finitely many premises is decidable. -/
def decidableEntailment (Δ : Finset (PL.Proposition Atom)) (A : PL.Proposition Atom) :
    Decidable (∀ v : Valuation Atom, (∀ B ∈ Δ, v.eval B = .true) → v.eval A = .true) :=
  decidable_of_iff _ valid_ofEntailment_iff

end Sequent

end Kleene

end Cslib.Logic
