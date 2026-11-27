/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Ebl2027.Logics.Kleene.SignedFormula
public import Cslib.Foundations.Logic.InferenceSystem.Defs

/-! # A three-sided sequent calculus for Kleene's strong three-valued logic

The sequent calculus for Kleene's strong three-valued logic (K3) of [Multlog2024], Section 3.

A sequent of [Multlog2024] is a triple `Γ_f | Γ_* | Γ_t` of finite sequences of formulas, one for
each truth value. Here a sequent is a single list of signed formulas (`Kleene.SignedFormula`),
pairs of a truth value and a formula: the component `Γ_v` consists of the formulas signed with
`v`. A valuation satisfies a sequent when some signed formula `(s, A)` in it has `A` evaluating to
`s`.

## Main definitions

- `Kleene.Sequent`: sequents, lists of signed formulas.
- `Kleene.Sequent.Satisfies`, `Kleene.Sequent.Valid`: satisfaction by a valuation, and validity.
- `Kleene.Derivation`: derivations in the sequent calculus, with the structural rules of
  weakening, exchange, contraction and cut.
- `Kleene.Derivation.CutFree`: the derivations in which the cut rule is not used.
- `Kleene.SC`: the sequent calculus as an inference system on sequents.

## Main results

- `Kleene.Sequent.satisfies_andF_iff` and friends: each logical rule is sound and invertible,
  valuation by valuation: the conclusion is satisfied if and only if every premise is.
- `Kleene.Derivation.exists_cutFree_of_perm`: a permutation of a sequent with a cut-free
  derivation has one.
- `Kleene.Derivation.exists_cutFree_of_subset`: so does any sequent containing all its signed
  formulas.

## Implementation notes

The calculus is that of Definition 10 of [Multlog2024], with two differences of presentation.

- A sequent is one list of signed formulas, not a triple of lists of formulas. The active formula
  of a rule is at the head of the list: the sequent `Γ, [v: A]` is `(v, A) :: Γ`.
- The exchange rule `Derivation.exch` swaps any two adjacent signed formulas. In [Multlog2024]
  the three components are separate sequences, so the exchange rule `x:v` only needs to swap two
  formulas with the same sign `v`.

The derived structural rules are stated as the existence of a cut-free derivation, and not as
functions on derivations: a permutation is a proof, from which a derivation cannot be computed.

Satisfaction and validity of a sequent are those of its finite set of signed formulas
(`Kleene.Sequent.satisfies_iff_signed`, `Kleene.Sequent.valid_iff_signed`).

Constructors of `Derivation` are named by connective and sign: `andU` is the rule `∧:*`.

## Notation

- `Γ ⨾ s ∶ A`: the sequent `Γ` extended by `A` signed with `s`, written `Γ, [s: A]` in
  [Multlog2024]. The notation associates to the left, so that `Γ ⨾ 𝐮 ∶ B ⨾ 𝐭 ∶ B` is
  `Γ, [*,t: B]`, the list `(𝐭, B) :: (𝐮, B) :: Γ`.

The same notation is used for finite sets of signed formulas (`Kleene.SignedFormula`). The
notation `𝐟`, `𝐮`, `𝐭` is that of signed formulas.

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

variable {Atom : Type u}

/-! ### Sequents -/

/-- A sequent is a list of signed formulas. -/
abbrev Sequent (Atom : Type u) := List (SignedFormula Atom)

/-- `Γ ⨾ s ∶ A` is the sequent `Γ` extended by the formula `A` signed with `s`. It is written
`Γ, [s: A]` in [Multlog2024]. -/
scoped notation:15 Γ:15 " ⨾ " s:max " ∶ " A:16 => List.cons (s, A) Γ

/-- A valuation satisfies a sequent when some signed formula `(s, A)` in it has `A` evaluating
to `s`. -/
def Sequent.Satisfies (v : Valuation Atom) (Γ : Sequent Atom) : Prop :=
  ∃ p ∈ Γ, v.eval p.2 = p.1

/-- A sequent is valid when every valuation satisfies it. -/
def Sequent.Valid (Γ : Sequent Atom) : Prop := ∀ v : Valuation Atom, Sequent.Satisfies v Γ

namespace Sequent

variable {v : Valuation Atom} {Γ Δ : Sequent Atom} {s : Value} {A B : Formula Atom}

/-- Satisfaction of a sequent is satisfaction of its finite set of signed formulas. -/
theorem satisfies_iff_signed [DecidableEq Atom] :
    Satisfies v Γ ↔ Signed.Satisfies v Γ.toFinset := by
  simp [Satisfies, Signed.Satisfies]

/-- Validity of a sequent is validity of its finite set of signed formulas. -/
theorem valid_iff_signed [DecidableEq Atom] : Valid Γ ↔ Signed.Valid Γ.toFinset :=
  forall_congr' fun _ => satisfies_iff_signed

theorem Satisfies.mono (h : Satisfies v Γ) (hsub : Γ ⊆ Δ) : Satisfies v Δ :=
  let ⟨p, hp, hv⟩ := h
  ⟨p, hsub hp, hv⟩

theorem Valid.mono (h : Valid Γ) (hsub : Γ ⊆ Δ) : Valid Δ := fun v => (h v).mono hsub

@[simp]
theorem not_satisfies_nil : ¬Satisfies v [] := by
  simp [Satisfies]

@[simp]
theorem satisfies_cons : Satisfies v (Γ ⨾ s ∶ A) ↔ v.eval A = s ∨ Satisfies v Γ := by
  simp [Satisfies]

@[simp]
theorem satisfies_append : Satisfies v (Γ ++ Δ) ↔ Satisfies v Γ ∨ Satisfies v Δ := by
  simp [Satisfies, or_and_right, exists_or]

/-! ### Soundness and invertibility of the logical rules

For each logical rule, a valuation satisfies the conclusion if and only if it satisfies every
premise. -/

/-- Decides a statement relating the satisfaction of sequents built by inserting signed formulas
over `A` and `B` into `Γ`, by cases on the values of `A` and `B`. -/
local macro "value_cases" v:ident Γ:ident A:ident B:ident : tactic => `(tactic|
  (simp only [satisfies_cons, Valuation.eval_and, Valuation.eval_or, Valuation.eval_imp]
   by_cases hΓ : Satisfies $v $Γ <;> cases hA : Valuation.eval $v $A <;>
     cases hB : Valuation.eval $v $B <;> simp [hΓ]))

theorem satisfies_notF_iff : Satisfies v (Γ ⨾ 𝐟 ∶ ¬ A) ↔
    Satisfies v (Γ ⨾ 𝐭 ∶ A) := by
  simp

theorem satisfies_notU_iff : Satisfies v (Γ ⨾ 𝐮 ∶ ¬ A) ↔
    Satisfies v (Γ ⨾ 𝐮 ∶ A) := by
  simp only [satisfies_cons, Valuation.eval_not]
  by_cases hΓ : Satisfies v Γ <;> cases hA : Valuation.eval v A <;> simp [hΓ]

theorem satisfies_notT_iff : Satisfies v (Γ ⨾ 𝐭 ∶ ¬ A) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ A) := by
  simp

theorem satisfies_andF_iff : Satisfies v (Γ ⨾ 𝐟 ∶ A ∧ B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ A ⨾ 𝐟 ∶ B) := by
  value_cases v Γ A B

theorem satisfies_andU_iff : Satisfies v (Γ ⨾ 𝐮 ∶ A ∧ B) ↔
    Satisfies v (Γ ⨾ 𝐮 ∶ B ⨾ 𝐭 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_andT_iff : Satisfies v (Γ ⨾ 𝐭 ∶ A ∧ B) ↔
    Satisfies v (Γ ⨾ 𝐭 ∶ B) ∧ Satisfies v (Γ ⨾ 𝐭 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_orF_iff : Satisfies v (Γ ⨾ 𝐟 ∶ A ∨ B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ B) ∧ Satisfies v (Γ ⨾ 𝐟 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_orU_iff : Satisfies v (Γ ⨾ 𝐮 ∶ A ∨ B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ B ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐟 ∶ A ⨾ 𝐮 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_orT_iff : Satisfies v (Γ ⨾ 𝐭 ∶ A ∨ B) ↔
    Satisfies v (Γ ⨾ 𝐭 ∶ A ⨾ 𝐭 ∶ B) := by
  value_cases v Γ A B

theorem satisfies_impF_iff : Satisfies v (Γ ⨾ 𝐟 ∶ A → B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ B) ∧ Satisfies v (Γ ⨾ 𝐭 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_impU_iff : Satisfies v (Γ ⨾ 𝐮 ∶ A → B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ B ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) ∧
    Satisfies v (Γ ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A) := by
  value_cases v Γ A B

theorem satisfies_impT_iff : Satisfies v (Γ ⨾ 𝐭 ∶ A → B) ↔
    Satisfies v (Γ ⨾ 𝐟 ∶ A ⨾ 𝐭 ∶ B) := by
  value_cases v Γ A B

end Sequent

/-! ### Derivations -/

/-- A derivation of a sequent in the sequent calculus for K3 of [Multlog2024], Definition 10.

The logical rules are named by connective and sign, so that `andU` is the rule `∧:*`. -/
inductive Derivation : Sequent Atom → Type u where
  /-- Axiom: a formula under all three signs. -/
  | ax (A : Formula Atom) : Derivation ([] ⨾ 𝐟 ∶ A ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A)
  /-- Weakening, the rules `w:v`. -/
  | weak {Γ : Sequent Atom} (s : Value) (A : Formula Atom) :
      Derivation Γ → Derivation (Γ ⨾ s ∶ A)
  /-- Exchange, the rules `x:v`: two adjacent signed formulas are swapped. -/
  | exch {Γ : Sequent Atom} (Δ : Sequent Atom) {p q : SignedFormula Atom} :
      Derivation (Δ ++ p :: q :: Γ) → Derivation (Δ ++ q :: p :: Γ)
  /-- Contraction, the rules `c:v`. -/
  | contr {Γ : Sequent Atom} {s : Value} {A : Formula Atom} :
      Derivation (Γ ⨾ s ∶ A ⨾ s ∶ A) → Derivation (Γ ⨾ s ∶ A)
  /-- Cut on a formula under two distinct signs, the rules `cut:vw`. The conclusion `Γ, Δ` is the
  list `Δ ++ Γ`, since the head of a list is the active end. -/
  | cut {Γ Δ : Sequent Atom} {s t : Value} (A : Formula Atom) (h : s ≠ t) :
      Derivation (Γ ⨾ s ∶ A) → Derivation (Δ ⨾ t ∶ A) → Derivation (Δ ++ Γ)
  /-- The rule `¬:f`. -/
  | notF {Γ : Sequent Atom} {A : Formula Atom} :
      Derivation (Γ ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐟 ∶ ¬ A)
  /-- The rule `¬:*`. -/
  | notU {Γ : Sequent Atom} {A : Formula Atom} :
      Derivation (Γ ⨾ 𝐮 ∶ A) →
      Derivation (Γ ⨾ 𝐮 ∶ ¬ A)
  /-- The rule `¬:t`. -/
  | notT {Γ : Sequent Atom} {A : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ A) →
      Derivation (Γ ⨾ 𝐭 ∶ ¬ A)
  /-- The rule `∧:f`. -/
  | andF {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ A ⨾ 𝐟 ∶ B) →
      Derivation (Γ ⨾ 𝐟 ∶ A ∧ B)
  /-- The rule `∧:*`. -/
  | andU {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐮 ∶ B ⨾ 𝐭 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐮 ∶ A ∧ B)
  /-- The rule `∧:t`. -/
  | andT {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐭 ∶ B) → Derivation (Γ ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐭 ∶ A ∧ B)
  /-- The rule `∨:f`. -/
  | orF {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ B) → Derivation (Γ ⨾ 𝐟 ∶ A) →
      Derivation (Γ ⨾ 𝐟 ∶ A ∨ B)
  /-- The rule `∨:*`. -/
  | orU {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ B ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐟 ∶ A ⨾ 𝐮 ∶ A) →
      Derivation (Γ ⨾ 𝐮 ∶ A ∨ B)
  /-- The rule `∨:t`. -/
  | orT {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐭 ∶ A ⨾ 𝐭 ∶ B) →
      Derivation (Γ ⨾ 𝐭 ∶ A ∨ B)
  /-- The rule `→:f`. -/
  | impF {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ B) → Derivation (Γ ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐟 ∶ A → B)
  /-- The rule `→:*`. -/
  | impU {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ B ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐮 ∶ B) →
      Derivation (Γ ⨾ 𝐮 ∶ A ⨾ 𝐭 ∶ A) →
      Derivation (Γ ⨾ 𝐮 ∶ A → B)
  /-- The rule `→:t`. -/
  | impT {Γ : Sequent Atom} {A B : Formula Atom} :
      Derivation (Γ ⨾ 𝐟 ∶ A ⨾ 𝐭 ∶ B) →
      Derivation (Γ ⨾ 𝐭 ∶ A → B)

/-- Type tag for the sequent calculus for K3. -/
opaque SC : Type := Empty

/-- The sequent calculus for K3 as an inference system on sequents. -/
instance : InferenceSystem SC (Sequent Atom) where
  derivation Γ := Derivation Γ

namespace Derivation

variable {Γ : Sequent Atom} {A B : Formula Atom}

/-- A derivation is cut-free when the cut rule is not used in it. -/
def CutFree : {Γ : Sequent Atom} → Derivation Γ → Prop
  | _, ax _ => True
  | _, weak _ _ d => d.CutFree
  | _, exch _ d => d.CutFree
  | _, contr d => d.CutFree
  | _, cut _ _ _ _ => False
  | _, notF d => d.CutFree
  | _, notU d => d.CutFree
  | _, notT d => d.CutFree
  | _, andF d => d.CutFree
  | _, andU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, andT d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, orF d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, orU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, orT d => d.CutFree
  | _, impF d₁ d₂ => d₁.CutFree ∧ d₂.CutFree
  | _, impU d₁ d₂ d₃ => d₁.CutFree ∧ d₂.CutFree ∧ d₃.CutFree
  | _, impT d => d.CutFree

/-! ### Derived structural rules

Exchange extends to arbitrary permutations, and weakening and contraction to passing to any
sequent that contains all the signed formulas of the given one. Neither uses cut. -/

variable {Γ Δ : Sequent Atom} {p : SignedFormula Atom}

/-- A permutation of a sequent with a cut-free derivation has a cut-free derivation, by exchange.
The sequent `Θ` is a part left in place. -/
private theorem exists_cutFree_append_of_perm (h : Γ.Perm Δ) (Θ : Sequent Atom) :
    (∃ d : Derivation (Θ ++ Γ), d.CutFree) → ∃ d : Derivation (Θ ++ Δ), d.CutFree := by
  induction h generalizing Θ with
  | nil => exact id
  | @cons p Γ Δ _ ih =>
    rw [List.append_cons Θ p Γ, List.append_cons Θ p Δ]
    exact ih (Θ ++ [p])
  | swap p q Γ => exact fun ⟨d, hd⟩ => ⟨.exch Θ d, hd⟩
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ Θ (ih₁ Θ h)

/-- Exchange, for permutations: a permutation of a sequent with a cut-free derivation has a
cut-free derivation. -/
theorem exists_cutFree_of_perm (h : Γ.Perm Δ) :
    (∃ d : Derivation Γ, d.CutFree) → ∃ d : Derivation Δ, d.CutFree :=
  exists_cutFree_append_of_perm h []

/-- Weakening, by a sequent: a sequent with a cut-free derivation still has one when extended by
further signed formulas. -/
theorem exists_cutFree_append_left (Δ : Sequent Atom) :
    (∃ d : Derivation Γ, d.CutFree) → ∃ d : Derivation (Δ ++ Γ), d.CutFree := by
  induction Δ with
  | nil => exact id
  | cons p Δ ih => exact fun h => let ⟨d, hd⟩ := ih h; ⟨.weak p.1 p.2 d, hd⟩

/-- Contraction, for a signed formula that occurs elsewhere in the sequent. -/
theorem exists_cutFree_of_cons_of_mem (hp : p ∈ Γ) :
    (∃ d : Derivation (p :: Γ), d.CutFree) → ∃ d : Derivation Γ, d.CutFree := by
  obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hp
  intro h
  obtain ⟨d, hd⟩ := exists_cutFree_of_perm (.cons p List.perm_middle) h
  exact exists_cutFree_of_perm List.perm_middle.symm ⟨.contr d, hd⟩

/-- Weakening and contraction, for sequents: if a sequent has a cut-free derivation, then so does
any sequent that contains all its signed formulas. -/
theorem exists_cutFree_of_subset (h : Γ ⊆ Δ) :
    (∃ d : Derivation Γ, d.CutFree) → ∃ d : Derivation Δ, d.CutFree := by
  intro hΓ
  -- Weaken to `Γ ++ Δ`, then contract the signed formulas of `Γ`, each of which is in `Δ`.
  have key : ∀ Γ : Sequent Atom, Γ ⊆ Δ →
      (∃ d : Derivation (Γ ++ Δ), d.CutFree) → ∃ d : Derivation Δ, d.CutFree := by
    intro Γ
    induction Γ with
    | nil => exact fun _ => id
    | cons p Γ ih =>
      intro h hd
      obtain ⟨hp, hΓ⟩ := List.cons_subset.1 h
      exact ih hΓ (exists_cutFree_of_cons_of_mem (List.mem_append_right Γ hp) hd)
  exact key Γ h (exists_cutFree_of_perm List.perm_append_comm (exists_cutFree_append_left Δ hΓ))

end Derivation

end Cslib.Logic.Kleene
