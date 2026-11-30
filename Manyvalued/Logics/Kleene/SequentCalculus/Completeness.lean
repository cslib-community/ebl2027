/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Manyvalued.Logics.Kleene.SequentCalculus.Soundness
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Completeness of the sequent calculus for K3

Every valid sequent has a cut-free derivation. With soundness, this gives Theorem 12 of
[Multlog2024] (a sequent is derivable if and only if it is valid) and Theorem 14 (the cut rule is
eliminable).

The proof is direct, and specific to K3. [Multlog2024] cites the general results for finite-valued
logics of [BaazFermullerZach1993] and [Zach1993].

A valid sequent is reduced by applying the logical rules backwards, to a compound signed formula
moved to the head of the sequent by exchange. Each logical rule is
invertible (`Kleene.Sequent.satisfies_andF_iff` and friends), so its premises are valid whenever
its conclusion is, and they are smaller in a suitable measure (`Kleene.Sequent.weight`). A valid
sequent with no connectives contains some atom under all three signs, and so follows from an axiom
by weakening: otherwise, the valuation that gives each atom a value it is not signed with would
falsify it.

Cut elimination is obtained semantically, from soundness and completeness, and not by a procedure
that transforms derivations.

## Main definitions

- `Kleene.Sequent.ofEntailment`: the sequent `[f,*: Δ], [t: A]` expressing that the list of
  premises `Δ` entails `A`.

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

variable {Atom : Type u}

/-! ### The measure -/

/-- The weight of a formula. An atom has weight zero, and a compound formula weighs more than any
two of its immediate subformulas together, repetitions allowed. -/
def weight : Formula Atom → ℕ
  | .atom _ => 0
  | .not A => (weight A) + 1
  | .and A B => 2 * (weight A + weight B) + 1
  | .or A B => 2 * (weight A + weight B) + 1
  | .imp A B => 2 * (weight A + weight B) + 1

namespace Sequent

variable {Γ Δ : Sequent Atom} {p q : SignedFormula Atom}

/-- The weight of a sequent is the sum of the weights of its signed formulas. -/
def weight (Γ : Sequent Atom) : ℕ := (Γ.map fun p => Kleene.weight p.2).sum

@[simp]
theorem weight_cons (p : SignedFormula Atom) (Γ : Sequent Atom) :
    weight (p :: Γ) = Kleene.weight p.2 + weight Γ := by
  simp [weight]

theorem weight_eq_of_perm (h : Γ.Perm Δ) : weight Γ = weight Δ :=
  (h.map _).sum_eq

theorem weight_erase [DecidableEq Atom] (h : p ∈ Δ) :
    Kleene.weight p.2 + weight (Δ.erase p) = weight Δ := by
  rw [← weight_cons, weight_eq_of_perm (List.perm_cons_erase h)]

/-! ### Sequents without connectives -/

/-- A valid sequent in which no connective occurs has a cut-free derivation: an axiom followed by
a weakening. -/
theorem Valid.exists_cutFree_of_weight_eq_zero (h : Valid Δ)
    (hΔ : ∀ p ∈ Δ, Kleene.weight p.2 = 0) : ∃ d : Derivation Δ, d.CutFree := by
  classical
  by_cases hax : ∃ x : Atom, (Value.false, Formula.atom x) ∈ Δ ∧
      (Value.unknown, Formula.atom x) ∈ Δ ∧ (Value.true, Formula.atom x) ∈ Δ
  · obtain ⟨x, hf, hu, ht⟩ := hax
    exact Derivation.exists_cutFree_of_subset (by simp [hf, hu, ht])
      ⟨.ax (.atom x), by simp [Derivation.CutFree]⟩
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
  classical
  induction hn : Δ.weight using Nat.strong_induction_on generalizing Δ with
  | _ n ih =>
  subst hn
  by_cases hΔ : ∀ p ∈ Δ, Kleene.weight p.2 = 0
  · exact h.exists_cutFree_of_weight_eq_zero hΔ
  push Not at hΔ
  obtain ⟨⟨s, C⟩, hp, hC⟩ := hΔ
  -- Move the compound signed formula `(s, C)` to the head, and reduce it by the rule for its
  -- connective and sign.
  have hperm := List.perm_cons_erase hp
  suffices ∃ d : Derivation ((s, C) :: Δ.erase (s, C)), d.CutFree from
    Derivation.exists_cutFree_of_perm hperm.symm this
  have h' : Valid ((s, C) :: Δ.erase (s, C)) := h.mono hperm.subset
  have hw : Kleene.weight C + weight (Δ.erase (s, C)) = weight Δ := weight_erase hp
  have lt₁ {q : SignedFormula Atom} (hq : Kleene.weight q.2 < Kleene.weight C) :
      weight (q :: Δ.erase (s, C)) < weight Δ := by
    rw [weight_cons]
    omega
  have lt₂ {q₁ q₂ : SignedFormula Atom}
      (hq : Kleene.weight q₁.2 + Kleene.weight q₂.2 < Kleene.weight C) :
      weight (q₁ :: q₂ :: Δ.erase (s, C)) < weight Δ := by
    rw [weight_cons, weight_cons]
    omega
  cases C with
  | atom x => simp [Kleene.weight] at hC
  | not A =>
    cases s with
    | false =>
      obtain ⟨d, hd⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_notF_iff.1 (h' v)) rfl
      exact ⟨.notF d, hd⟩
    | unknown =>
      obtain ⟨d, hd⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_notU_iff.1 (h' v)) rfl
      exact ⟨.notU d, hd⟩
    | true =>
      obtain ⟨d, hd⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_notT_iff.1 (h' v)) rfl
      exact ⟨.notT d, hd⟩
  | and A B =>
    cases s with
    | false =>
      obtain ⟨d, hd⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_andF_iff.1 (h' v)) rfl
      exact ⟨.andF d, hd⟩
    | unknown =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andU_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andU_iff.1 (h' v)).2.1) rfl
      obtain ⟨d₃, hd₃⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andU_iff.1 (h' v)).2.2) rfl
      exact ⟨.andU d₁ d₂ d₃, hd₁, hd₂, hd₃⟩
    | true =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andT_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_andT_iff.1 (h' v)).2) rfl
      exact ⟨.andT d₁ d₂, hd₁, hd₂⟩
  | or A B =>
    cases s with
    | false =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orF_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orF_iff.1 (h' v)).2) rfl
      exact ⟨.orF d₁ d₂, hd₁, hd₂⟩
    | unknown =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orU_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orU_iff.1 (h' v)).2.1) rfl
      obtain ⟨d₃, hd₃⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_orU_iff.1 (h' v)).2.2) rfl
      exact ⟨.orU d₁ d₂ d₃, hd₁, hd₂, hd₃⟩
    | true =>
      obtain ⟨d, hd⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_orT_iff.1 (h' v)) rfl
      exact ⟨.orT d, hd⟩
  | imp A B =>
    cases s with
    | false =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impF_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₁ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impF_iff.1 (h' v)).2) rfl
      exact ⟨.impF d₁ d₂, hd₁, hd₂⟩
    | unknown =>
      obtain ⟨d₁, hd₁⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impU_iff.1 (h' v)).1) rfl
      obtain ⟨d₂, hd₂⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impU_iff.1 (h' v)).2.1) rfl
      obtain ⟨d₃, hd₃⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => (satisfies_impU_iff.1 (h' v)).2.2) rfl
      exact ⟨.impU d₁ d₂ d₃, hd₁, hd₂, hd₃⟩
    | true =>
      obtain ⟨d, hd⟩ := ih _ (lt₂ (by dsimp only [Kleene.weight]; omega))
        (fun v => satisfies_impT_iff.1 (h' v)) rfl
      exact ⟨.impT d, hd⟩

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

variable {Δ : List (Formula Atom)} {A : Formula Atom}

/-- The sequent `[f,*: Δ], [t: A]`: each premise in `Δ` signed with `false` and with `unknown`,
and the conclusion `A` signed with `true`. -/
def ofEntailment (Δ : List (Formula Atom)) (A : Formula Atom) : Sequent Atom :=
  (.true, A) :: (Δ.map (Prod.mk .false) ++ Δ.map (Prod.mk .unknown))

/-- The signed formulas of the sequent `[f,*: Δ], [t: A]`. -/
theorem toFinset_ofEntailment [DecidableEq Atom] :
    (ofEntailment Δ A).toFinset = Signed.ofEntailment Δ.toFinset A := by
  simp [ofEntailment, Signed.ofEntailment, List.toFinset_map]

/-- `Δ` entails `A` if and only if the sequent `[f,*: Δ], [t: A]` is valid
([Multlog2024], Proposition 9). -/
theorem valid_ofEntailment_iff : Valid (ofEntailment Δ A) ↔ Entails {B | B ∈ Δ} A := by
  classical
  rw [valid_iff_signed, toFinset_ofEntailment, Signed.valid_ofEntailment_iff, List.coe_toFinset]

/-- `Δ` entails `A` if and only if the sequent `[f,*: Δ], [t: A]` is derivable
([Multlog2024], Corollary 13). -/
theorem derivableIn_ofEntailment_iff :
    DerivableIn SC (ofEntailment Δ A) ↔ Entails {B | B ∈ Δ} A :=
  derivableIn_iff_valid.trans valid_ofEntailment_iff

end Sequent

end Cslib.Logic.Kleene
