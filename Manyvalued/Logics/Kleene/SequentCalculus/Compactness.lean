/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Manyvalued.Logics.Kleene.SequentCalculus.Completeness
public import Manyvalued.Logics.Kleene.Topology
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Compactness.Compact

/-! # Compactness for K3

Consequence in Kleene's strong three-valued logic (K3) is compact: a proposition that follows from
a set of premises follows from finitely many of them. With completeness, consequence from an
arbitrary set of premises is captured by the sequent calculus.

In K3 a proposition that is not true need not have a true negation, so consequence does not reduce
to unsatisfiability, and the usual forms of the compactness theorem are not interchangeable. The
form proved first is for signed formulas: if every valuation satisfies some member of a set of
signed formulas, then it has a finite subset that is valid. The forms for consequence
and for satisfiability follow from it.

The proof is topological. A valuation is a point of the product of copies of `Kleene.Value`, one
for each atom, which is compact because `Kleene.Value` is finite and discrete. The value of a
proposition is continuous in the valuation, so the valuations satisfying a signed formula form an
open set. A set of signed formulas that every valuation satisfies is thus an open cover, and a
finite subcover is a valid finite subset. There is no restriction on the type of atoms.

## Main definitions

- `Kleene.Satisfiable`: a set of propositions is satisfiable when some valuation satisfies all of
  them.

## Main results

- `Kleene.Valuation.continuous_eval`: the value of a proposition is continuous in the valuation.
- `Kleene.Signed.exists_valid_subset_iff`: a set of signed formulas has a valid finite subset if
  and only if every valuation satisfies some member of it.
- `Kleene.entails_iff_exists_finset`: a proposition follows from a set of premises if and only if
  it follows from a finite subset.
- `Kleene.satisfiable_iff_forall_finset`: a set of propositions is satisfiable if and only if
  every finite subset is.
- `Kleene.entails_iff_exists_derivableIn`: strong completeness. `Γ` entails `A` if and only if
  the sequent `[f,*: Δ], [t: A]` is derivable for some list `Δ` of members of `Γ`.

## Implementation notes

The compactness theorems are statements about the semantics, and do not assume that equality of
atoms is decidable.

Strong completeness suggests defining derivability from a set of premises, as derivability of
`[f,*: Δ], [t: A]` for some list `Δ` of them, and showing that it is a consequence relation in
the sense of [CSLib PR #1216](https://github.com/leanprover/cslib/pull/1216). This is left until
that PR is merged.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene

open InferenceSystem

variable {Atom : Type u}

/-! ### The space of valuations -/

/-- The value of a proposition is continuous in the valuation. -/
theorem Valuation.continuous_eval (A : Formula Atom) :
    Continuous fun v : Valuation Atom => v.eval A := by
  induction A with
  | atom x => exact continuous_apply x
  | not A ihA => exact (continuous_of_discreteTopology (f := fun p : Value => pᶜ)).comp ihA
  | and A B ihA ihB =>
    exact (continuous_of_discreteTopology (f := fun p : Value × Value => p.1 ⊓ p.2)).comp
      (ihA.prodMk ihB)
  | or A B ihA ihB =>
    exact (continuous_of_discreteTopology (f := fun p : Value × Value => p.1 ⊔ p.2)).comp
      (ihA.prodMk ihB)
  | imp A B ihA ihB =>
    exact (continuous_of_discreteTopology (f := fun p : Value × Value => p.1ᶜ ⊔ p.2)).comp
      (ihA.prodMk ihB)

/-- The valuations giving a proposition a fixed value form a clopen set. -/
theorem Valuation.isClopen_setOf_eval_eq (A : Formula Atom) (s : Value) :
    IsClopen {v : Valuation Atom | v.eval A = s} :=
  (isClopen_discrete {s}).preimage (Valuation.continuous_eval A)

/-! ### Compactness for signed formulas -/

/-- Compactness, for signed formulas: a set of signed formulas has a valid finite subset if and
only if every valuation satisfies some member of it. -/
theorem Signed.exists_valid_subset_iff {S : Set (SignedFormula Atom)} :
    (∃ Γ : Finset (SignedFormula Atom), ↑Γ ⊆ S ∧ Signed.Valid Γ) ↔
      ∀ v : Valuation Atom, ∃ p ∈ S, v.eval p.2 = p.1 := by
  constructor
  · rintro ⟨Γ, hΓ, h⟩ v
    obtain ⟨p, hp, hv⟩ := h v
    exact ⟨p, hΓ hp, hv⟩
  · intro h
    -- The valuations satisfying a member of `S` are an open cover of the space of valuations.
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun p : S => {v : Valuation Atom | v.eval p.val.2 = p.val.1})
      (fun p => (Valuation.isClopen_setOf_eval_eq p.val.2 p.val.1).isOpen)
      (fun v _ => let ⟨p, hp, hv⟩ := h v; Set.mem_iUnion.2 ⟨⟨p, hp⟩, hv⟩)
    refine ⟨t.map (Function.Embedding.subtype _), ?_, fun v => ?_⟩
    · intro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
      exact q.property
    · obtain ⟨q, hq, hv⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ v))
      exact ⟨q.val, Finset.mem_map.2 ⟨q, hq, rfl⟩, hv⟩

/-! ### Compactness for consequence and satisfiability -/

variable {Γ : Set (Formula Atom)} {A : Formula Atom}

/-- Compactness, for consequence: a proposition follows from a set of premises if and only if it
follows from a finite subset. -/
theorem entails_iff_exists_finset :
    Entails Γ A ↔ ∃ Δ : Finset (Formula Atom), ↑Δ ⊆ Γ ∧ Entails (↑Δ) A := by
  classical
  constructor
  · intro h
    -- The set `[f,*: Γ], [t: A]` of signed formulas is satisfied by every valuation.
    obtain ⟨Γ', hΓ', hvalid⟩ := Signed.exists_valid_subset_iff
      (S := insert (.true, A) (Prod.mk .false '' Γ ∪ Prod.mk .unknown '' Γ)) |>.2 fun v => by
        by_cases hΓ : ∀ B ∈ Γ, v.eval B = .true
        · exact ⟨(.true, A), by simp, h v hΓ⟩
        · push Not at hΓ
          obtain ⟨B, hB, hne⟩ := hΓ
          refine ⟨(v.eval B, B), ?_, rfl⟩
          cases hv : v.eval B <;> simp_all
    -- The premises occurring in the finite subset entail `A`.
    refine ⟨(Γ'.filter fun p => p.1 ≠ .true).image Prod.snd, ?_, fun v hv => ?_⟩
    · intro B hB
      obtain ⟨⟨s, C⟩, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
      obtain ⟨hp, hs⟩ := Finset.mem_filter.1 hp
      rcases hΓ' hp with heq | ⟨D, hD, heq⟩ | ⟨D, hD, heq⟩
      · exact absurd (congrArg Prod.fst heq) hs
      · obtain rfl : D = C := congrArg Prod.snd heq
        exact hD
      · obtain rfl : D = C := congrArg Prod.snd heq
        exact hD
    · obtain ⟨⟨s, C⟩, hp, hC⟩ := hvalid v
      by_cases hs : s = .true
      · rcases hΓ' hp with heq | ⟨D, -, heq⟩ | ⟨D, -, heq⟩
        · obtain rfl : C = A := congrArg Prod.snd heq
          exact hC.trans hs
        · exact absurd ((congrArg Prod.fst heq).trans hs) (by simp)
        · exact absurd ((congrArg Prod.fst heq).trans hs) (by simp)
      · have hmem : C ∈ (Γ'.filter fun p => p.1 ≠ .true).image Prod.snd :=
          Finset.mem_image.2 ⟨(s, C), Finset.mem_filter.2 ⟨hp, hs⟩, rfl⟩
        exact absurd (hC.symm.trans (hv C (Finset.mem_coe.2 hmem))) hs
  · rintro ⟨Δ, hΔ, h⟩ v hv
    exact h v fun B hB => hv B (hΔ hB)

/-- A set of propositions is satisfiable when some valuation satisfies all of them. -/
def Satisfiable (Γ : Set (Formula Atom)) : Prop :=
  ∃ v : Valuation Atom, ∀ B ∈ Γ, Satisfies v B

/-- A set of propositions is unsatisfiable if and only if it entails a contradiction `A ∧ ¬A`,
which no valuation satisfies. -/
theorem not_satisfiable_iff_entails_and_not (A : Formula Atom) :
    ¬Satisfiable Γ ↔ Entails Γ (A ∧ ¬A) := by
  have h (v : Valuation Atom) : ¬Satisfies v (A ∧ ¬A) := by
    simp only [satisfies_iff, Valuation.eval_and, Valuation.eval_not]
    cases v.eval A <;> decide
  simp [Satisfiable, Entails, h]

theorem Satisfiable.mono {Δ : Set (Formula Atom)} (h : Satisfiable Γ) (hsub : Δ ⊆ Γ) :
    Satisfiable Δ :=
  let ⟨v, hv⟩ := h
  ⟨v, fun B hB => hv B (hsub hB)⟩

/-- Compactness, for satisfiability: a set of propositions is satisfiable if and only if every
finite subset is. -/
theorem satisfiable_iff_forall_finset :
    Satisfiable Γ ↔ ∀ Δ : Finset (Formula Atom),
      ↑Δ ⊆ Γ → Satisfiable (Δ : Set (Formula Atom)) := by
  refine ⟨fun h Δ hΔ => h.mono hΔ, fun h => ?_⟩
  by_contra hΓ
  -- `Γ` is nonempty, since the empty set is satisfiable; take a contradiction over one of its
  -- members.
  obtain ⟨A, -⟩ : Γ.Nonempty := Set.ne_empty_iff_nonempty.1 fun he =>
    hΓ ⟨fun _ => .unknown, by simp [he]⟩
  obtain ⟨Δ, hΔ, hA⟩ :=
    entails_iff_exists_finset.1 ((not_satisfiable_iff_entails_and_not A).1 hΓ)
  exact (not_satisfiable_iff_entails_and_not A).2 hA (h Δ hΔ)

/-! ### Strong completeness -/

/-- Strong completeness: `Γ` entails `A` if and only if the sequent `[f,*: Δ], [t: A]` is
derivable for some list `Δ` of members of `Γ`. -/
theorem entails_iff_exists_derivableIn :
    Entails Γ A ↔ ∃ Δ : List (Formula Atom),
      (∀ B ∈ Δ, B ∈ Γ) ∧ DerivableIn SC (Sequent.ofEntailment Δ A) := by
  simp only [Sequent.derivableIn_ofEntailment_iff]
  rw [entails_iff_exists_finset]
  constructor
  · rintro ⟨Δ, hΔ, h⟩
    exact ⟨Δ.toList, fun B hB => hΔ (Finset.mem_toList.1 hB), by simpa using h⟩
  · rintro ⟨Δ, hΔ, h⟩
    classical
    exact ⟨Δ.toFinset, fun B hB => hΔ B (List.mem_toFinset.1 hB), by simpa using h⟩

end Cslib.Logic.Kleene
