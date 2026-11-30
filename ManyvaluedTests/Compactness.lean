import Manyvalued

/-! # Examples for compactness

Consequence from, and satisfiability of, infinite sets of premises over the atoms `ℕ`. A question
about an infinite set is reduced to one about a finite subset, which is decided by truth tables. -/

namespace ManyvaluedTests.Compactness

open Cslib.Logic Cslib.Logic.Kleene Cslib.Logic.InferenceSystem

/-- An atom. -/
abbrev p : Formula ℕ := .atom 0

/-- Another atom. -/
abbrev q : Formula ℕ := .atom 1

/-- All the atoms: an infinite set of premises. -/
abbrev atoms : Set (Formula ℕ) := Set.range Formula.atom

/-! ### Consequence -/

/-- Explosion, from infinitely many premises: the atoms with `¬p` entail the contradiction
`p ∧ ¬p`. -/
theorem atoms_union_not_entails_and_not : Entails (atoms ∪ {¬p}) (p ∧ ¬p) :=
  entails_iff_exists_finset.2 ⟨{p, ¬p}, by simp [Set.insert_subset_iff], by decide⟩

/-- A premise outside a finite subset can be used: the atoms other than `q`, with `p → q`,
entail `q`. -/
theorem entails_q : Entails (atoms \ {q} ∪ {p → q}) q :=
  entails_iff_exists_finset.2 ⟨{p, p → q}, by simp [Set.insert_subset_iff, p, q], by decide⟩

/-- The atoms other than `q` do not entail `q`: the valuation that makes only `q` unknown. -/
example : ¬Entails (atoms \ {q}) q := fun h => by
  have := h (fun n => if n = 1 then .unknown else .true) (by
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    have : n ≠ 1 := fun h => hn (by simp [h])
    simp [Satisfies, this])
  simp [Satisfies] at this

/-! ### Satisfiability -/

/-- The set of all atoms is satisfiable. -/
example : Satisfiable atoms := ⟨fun _ => .true, by rintro _ ⟨n, rfl⟩; rfl⟩

/-- The atoms with `¬p` are not satisfiable. -/
theorem not_satisfiable_atoms_union_not : ¬Satisfiable (atoms ∪ {¬p}) := by
  rintro ⟨v, hv⟩
  have hp : Satisfies v p := hv p (.inl ⟨0, rfl⟩)
  have hnp : Satisfies v (¬p) := hv (¬p) (.inr rfl)
  simp only [satisfies_iff, Valuation.eval_not] at hp hnp
  simp [hp] at hnp

/-- So some finite subset of them is not satisfiable. -/
example : ∃ Δ : Finset (Formula ℕ),
    ↑Δ ⊆ atoms ∪ {¬p} ∧ ¬Satisfiable (Δ : Set (Formula ℕ)) := by
  have := mt satisfiable_iff_forall_finset.2 not_satisfiable_atoms_union_not
  push Not at this
  exact this

/-! ### Strong completeness -/

/-- An entailment from infinitely many premises is witnessed by a derivable sequent. -/
example : ∃ Δ : List (Formula ℕ),
    (∀ B ∈ Δ, B ∈ atoms \ {q} ∪ {p → q}) ∧ DerivableIn SC (Sequent.ofEntailment Δ q) :=
  entails_iff_exists_derivableIn.1 entails_q

end ManyvaluedTests.Compactness
