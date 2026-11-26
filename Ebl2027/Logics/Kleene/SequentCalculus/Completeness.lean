/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Ebl2027.Logics.Kleene.SequentCalculus.Soundness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Completeness of the sequent calculus for K3

Every valid sequent has a cut-free derivation. With soundness, this gives Theorem 12 of
[Multlog2024] (a sequent is derivable if and only if it is valid) and Theorem 14 (the cut rule is
eliminable).

The proof is direct, and specific to K3. [Multlog2024] cites the general results for finite-valued
logics of [BaazFermullerZach1993] and [Zach1993].

A valid sequent is reduced by applying the logical rules backwards. Each logical rule is
invertible (`Kleene.Sequent.satisfies_andF_iff` and friends), so its premises are valid whenever
its conclusion is, and they are smaller in a suitable measure (`Kleene.Sequent.weight`). A valid
sequent with no connectives contains the falsum signed with `false`, or some atom under all three
signs, and so follows from an axiom by weakening: otherwise, the valuation that gives each atom a
value it is not signed with would falsify it.

Cut elimination is obtained semantically, from soundness and completeness, and not by a procedure
that transforms derivations.

## Main definitions

- `Kleene.Sequent.ofEntailment`: the sequent `[f,*: Δ], [t: A]` expressing that the finite set
  of premises `Δ` entails `A`.

## Main results

- `Kleene.Sequent.Valid.exists_cutFree`: a valid sequent has a cut-free derivation.
- `Kleene.Sequent.derivableIn_iff_valid`: a sequent is derivable if and only if it is valid.
- `Kleene.Derivation.exists_cutFree`: cut elimination.
- `Kleene.Sequent.valid_ofEntailment_iff`, `Kleene.Sequent.derivableIn_ofEntailment_iff`: `Δ`
  entails `A` if and only if `[f,*: Δ], [t: A]` is valid, if and only if it is derivable
  (Proposition 9 and Corollary 13 of [Multlog2024]).

## References

- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
- [BaazFermullerZach1993] M. Baaz, C. G. Fermüller, R. Zach, *Elimination of cuts in first-order
  finite-valued logics*.
- [Zach1993] R. Zach, *Proof theory of finite-valued logics*.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene

open InferenceSystem

variable {Atom : Type u} [DecidableEq Atom]

/-! ### The measure -/

/-- The weight of a proposition. An atom or the falsum has weight zero, and a compound proposition
weighs more than any two of its immediate subformulas together, repetitions allowed. -/
def weight : Formula Atom → ℕ
  | .atom _ => 0
  | .not A => (weight A) + 1
  | .and A B => 2 * (weight A + weight B) + 1
  | .or A B => 2 * (weight A + weight B) + 1
  | .imp A B => 2 * (weight A + weight B) + 1

namespace Sequent

variable {Γ Δ : Sequent Atom} {p q q₁ q₂ : SignedFormula Atom}

/-- The weight of a sequent is the sum of the weights of its signed formulas. -/
def weight (Γ : Sequent Atom) : ℕ := ∑ p ∈ Γ, Kleene.weight p.2

theorem weight_insert_le (p : SignedFormula Atom) (Γ : Sequent Atom) :
    weight (insert p Γ) ≤ Kleene.weight p.2 + weight Γ := by
  by_cases h : p ∈ Γ
  · simp [Finset.insert_eq_of_mem h]
  · simp [weight, Finset.sum_insert h]

theorem weight_erase (h : p ∈ Δ) : Kleene.weight p.2 + weight (Δ.erase p) = weight Δ :=
  Finset.add_sum_erase Δ (fun p => Kleene.weight p.2) h

/-- Replacing a signed formula by a lighter one decreases the weight. -/
theorem weight_insert_erase_lt (hp : p ∈ Δ) (h : Kleene.weight q.2 < Kleene.weight p.2) :
    weight (insert q (Δ.erase p)) < weight Δ := by
  have := weight_insert_le q (Δ.erase p)
  have := weight_erase hp
  omega

/-- Replacing a signed formula by two that are together lighter decreases the weight. -/
theorem weight_insert_insert_erase_lt (hp : p ∈ Δ)
    (h : Kleene.weight q₁.2 + Kleene.weight q₂.2 < Kleene.weight p.2) :
    weight (insert q₁ (insert q₂ (Δ.erase p))) < weight Δ := by
  have := weight_insert_le q₁ (insert q₂ (Δ.erase p))
  have := weight_insert_le q₂ (Δ.erase p)
  have := weight_erase hp
  omega

/-! ### Sequents without connectives -/

/-- A valid sequent in which no connective occurs has a cut-free derivation: an axiom followed by
a weakening. -/
theorem Valid.exists_cutFree_of_weight_eq_zero (h : Valid Δ)
    (hΔ : ∀ p ∈ Δ, Kleene.weight p.2 = 0) : ∃ d : Derivation Δ, d.CutFree := by
  -- by_cases hbot : (Value.false, (⊥ : Formula Atom)) ∈ Δ
  -- · exact ⟨.weak (by simpa using hbot) .botF, by simp [Derivation.CutFree]⟩
  by_cases hax : ∃ x : Atom, (Value.false, Formula.atom x) ∈ Δ ∧
      (Value.unknown, Formula.atom x) ∈ Δ ∧ (Value.true, Formula.atom x) ∈ Δ
  · obtain ⟨x, hf, hu, ht⟩ := hax
    exact ⟨.weak (by simp [Finset.insert_subset_iff, hf, hu, ht]) (.ax (.atom x)),
      by simp [Derivation.CutFree]⟩
  exfalso
  -- Give each atom a value it is not signed with.
  let val : Valuation Atom := fun x =>
    if (Value.false, Formula.atom x) ∈ Δ then
      if (Value.unknown, Formula.atom x) ∈ Δ then .true else .unknown
    else .false
  have hval (x : Atom) : (val x, Formula.atom x) ∉ Δ := by
    simp only [val]
    split_ifs with h₁ h₂
    · exact fun h₃ => hax ⟨x, h₁, h₂, h₃⟩
    · exact h₂
    · exact h₁
  obtain ⟨⟨s, C⟩, hp, hC⟩ := h val
  cases C with
  | atom x =>
    obtain rfl : val x = s := hC
    exact hval x hp
  | not A => simpa [Kleene.weight] using hΔ _ hp
  | and A B => simpa [Kleene.weight] using hΔ _ hp
  | or A B => simpa [Kleene.weight] using hΔ _ hp
  | imp A B => simpa [Kleene.weight] using hΔ _ hp

/-! ### Completeness -/

/-- Completeness: a valid sequent has a cut-free derivation. -/
theorem Valid.exists_cutFree (h : Valid Δ) : ∃ d : Derivation Δ, d.CutFree := by
  induction hn : Δ.weight using Nat.strong_induction_on generalizing Δ with
  | _ n ih =>
  subst hn
  by_cases hΔ : ∀ p ∈ Δ, Kleene.weight p.2 = 0
  · exact h.exists_cutFree_of_weight_eq_zero hΔ
  push Not at hΔ
  obtain ⟨⟨s, C⟩, hp, hC⟩ := hΔ
  -- Reduce the compound signed formula `(s, C)`, by the rule for its connective and sign.
  have hsub : insert (s, C) (Δ.erase (s, C)) ⊆ Δ := (Finset.insert_erase hp).subset
  have h' : Valid (insert (s, C) (Δ.erase (s, C))) := by rwa [Finset.insert_erase hp]
  have lt₁ {q : SignedFormula Atom} (hq : Kleene.weight q.2 < Kleene.weight C) :=
    weight_insert_erase_lt (q := q) hp hq
  have lt₂ {q₁ q₂ : SignedFormula Atom}
      (hq : Kleene.weight q₁.2 + Kleene.weight q₂.2 < Kleene.weight C) :=
    weight_insert_insert_erase_lt (q₁ := q₁) (q₂ := q₂) hp hq
  cases C with
  | atom x => simp [Kleene.weight] at hC
  | not A =>
    cases s with
    | false =>
      obtain ⟨d, hd⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_notF_iff.1 (h' v)) rfl
      exact ⟨.weak hsub (.notF d), hd⟩
    | unknown =>
      obtain ⟨d, hd⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_notU_iff.1 (h' v)) rfl
      exact ⟨.weak hsub (.notU d), hd⟩
    | true =>
      obtain ⟨d, hd⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_notT_iff.1 (h' v)) rfl
      exact ⟨.weak hsub (.notT d), hd⟩
  | and A B =>
    cases s with
    | false =>
      obtain ⟨d, hd⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_andF_iff.1 (h' v)) rfl
      exact ⟨.weak hsub (.andF d), hd⟩
    | unknown =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andU_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andU_iff.1 (h' v)).2.1) rfl
      obtain ⟨d₃, hd₃⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andU_iff.1 (h' v)).2.2) rfl
      exact ⟨.weak hsub (.andU d₁ d₂ d₃), hd₁, hd₂, hd₃⟩
    | true =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andT_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andT_iff.1 (h' v)).2) rfl
      exact ⟨.weak hsub (.andT d₁ d₂), hd₁, hd₂⟩
  | or A B =>
    cases s with
    | false =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orF_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orF_iff.1 (h' v)).2) rfl
      exact ⟨.weak hsub (.orF d₁ d₂), hd₁, hd₂⟩
    | unknown =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orU_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orU_iff.1 (h' v)).2.1) rfl
      obtain ⟨d₃, hd₃⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orU_iff.1 (h' v)).2.2) rfl
      exact ⟨.weak hsub (.orU d₁ d₂ d₃), hd₁, hd₂, hd₃⟩
    | true =>
      obtain ⟨d, hd⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_orT_iff.1 (h' v)) rfl
      exact ⟨.weak hsub (.orT d), hd⟩
  | imp A B =>
    cases s with
    | false =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impF_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impF_iff.1 (h' v)).2) rfl
      exact ⟨.weak hsub (.impF d₁ d₂), hd₁, hd₂⟩
    | unknown =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impU_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impU_iff.1 (h' v)).2.1) rfl
      obtain ⟨d₃, hd₃⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impU_iff.1 (h' v)).2.2) rfl
      exact ⟨.weak hsub (.impU d₁ d₂ d₃), hd₁, hd₂, hd₃⟩
    | true =>
      obtain ⟨d, hd⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_impT_iff.1 (h' v)) rfl
      exact ⟨.weak hsub (.impT d), hd⟩

/-- A sequent is derivable if and only if it is valid ([Multlog2024], Theorem 12). -/
theorem derivableIn_iff_valid : DerivableIn SC Γ ↔ Valid Γ :=
  ⟨valid_of_derivableIn, fun h => let ⟨d, _⟩ := h.exists_cutFree; ⟨d⟩⟩

end Sequent

/-- Cut elimination: the end-sequent of a derivation has a cut-free derivation
([Multlog2024], Theorem 14). -/
theorem Derivation.exists_cutFree {Γ : Sequent Atom} (d : Derivation Γ) :
    ∃ d' : Derivation Γ, d'.CutFree :=
  d.valid.exists_cutFree

/-! ### Entailment -/

namespace Sequent

variable {Δ : Finset (Formula Atom)} {A : Formula Atom}

/-- The sequent `[f,*: Δ], [t: A]`: each premise in `Δ` signed with `false` and with `unknown`,
and the conclusion `A` signed with `true`. -/
def ofEntailment (Δ : Finset (Formula Atom)) (A : Formula Atom) : Sequent Atom :=
  insert (.true, A) (Δ.image (Prod.mk .false) ∪ Δ.image (Prod.mk .unknown))

/-- `Δ` entails `A` if and only if the sequent `[f,*: Δ], [t: A]` is valid
([Multlog2024], Proposition 9). -/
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

/-- `Δ` entails `A` if and only if the sequent `[f,*: Δ], [t: A]` is derivable
([Multlog2024], Corollary 13). -/
theorem derivableIn_ofEntailment_iff : DerivableIn SC (ofEntailment Δ A) ↔ Entails (↑Δ) A :=
  derivableIn_iff_valid.trans valid_ofEntailment_iff

end Sequent

end Cslib.Logic.Kleene
