/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Manyvalued.Logics.Kleene.SignedFormula
public import Cslib.Foundations.Logic.InferenceSystem.Defs

/-! # Natural deduction for Kleene's strong three-valued logic

The natural deduction system for Kleene's strong three-valued logic (K3) of [Multlog2024],
Section 5.

A derivation concludes a finite set of formulas from a finite set of *signed* assumptions, each
signed with `f` or `*`. The judgement `Γ ⊢ Δ` holds semantically when every valuation either gives
some assumption `(s, A)` in `Γ` the value `s`, or makes some formula in `Δ` true. An assumption
signed `f` therefore stands for the hypothesis that its formula is not false, and a formula under
both signs for the hypothesis that it is true.

Each connective has an introduction rule, for the value `t`, and two elimination rules, for the
values `f` and `*`. An elimination rule has a *major premise*, which concludes the eliminated
formula from an assumption of it under the other undesignated sign.

## Main definitions

- `Kleene.NaturalDeduction.Ctx`: contexts, finite sets of signed formulas.
- `Kleene.NaturalDeduction.Derivation`: natural deduction derivations, in sequent style: the
  assumptions are explicit at each step.
- `Kleene.NaturalDeduction.Judgement`: a pair of a context and a finite set of conclusions.
- `Kleene.NaturalDeduction.ND`: natural deduction as an inference system on judgements.
- `Kleene.NaturalDeduction.Judgement.Satisfies`, `Kleene.NaturalDeduction.Judgement.Valid`:
  satisfaction of a judgement by a valuation, and validity.
- `Kleene.NaturalDeduction.Derivation.weaken`: weakening, of the assumptions and of the
  conclusions, as a derived rule.

## Implementation notes

The presentation follows that of natural deduction for propositional logic in CSLib
(`Cslib.Logics.Propositional.NaturalDeduction.Basic`), and differs from Definitions 21 and 22 of
[Multlog2024] as follows.

- Derivations are in sequent style. A premise written `Γ⁻, ⌈Δ⁻⌉ / Γ⁺` in [Multlog2024], in which
  the assumptions `Δ⁻` may be discharged, is here a derivation of `Γ⁺` from the context `Γ⁻`
  extended by `Δ⁻`.
- The rules are additive: all premises of a rule share the context and the side conclusions of
  its conclusion. In [Multlog2024] each premise has its own, and the conclusion collects them.
- There is no weakening rule. The rule `ass` applies in any context containing the two
  assumptions and with any conclusions containing the formula, and weakening is the derived rule
  `Derivation.weaken`. The initial derivations of [Multlog2024] are the instances of `ass` with
  no other assumptions or conclusions.
- A context may contain formulas signed `t`. No rule uses them.

Constructors of `Derivation` are named by connective, by `I` for introduction or `E` for
elimination, and for elimination rules by sign: `andEU` is the rule `∧e:*`.

## Notation

- `Γ ⊢ Δ`: the judgement with context `Γ` and conclusions `Δ`.

The notation `𝐟`, `𝐮`, `𝐭` is that of signed formulas. The context `Γ, [s: A]` of [Multlog2024]
is `insert (s, A) Γ`.

## References

- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
- [BaazFermullerZach1993b] M. Baaz, C. G. Fermüller, R. Zach, *Systematic construction of natural
  deduction systems for many-valued logics*.
- [Zach1993] R. Zach, *Proof theory of finite-valued logics*.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene.NaturalDeduction

open InferenceSystem

variable {Atom : Type u} [DecidableEq Atom]

/-- Contexts are finite sets of signed formulas. -/
abbrev Ctx (Atom : Type u) := Finset (SignedFormula Atom)

/-- A derivation of the formulas `Δ` from the assumptions `Γ` in the natural deduction system for
K3 of [Multlog2024], Definition 21.

The logical rules are named by connective, by introduction or elimination, and for elimination
rules by sign, so that `andEU` is the rule `∧e:*`. The first premise of an elimination rule is
its major premise. -/
inductive Derivation : Ctx Atom → Finset (Formula Atom) → Type u where
  /-- Assumption: a formula follows from the assumption of it under both undesignated signs. -/
  | ass {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A : Formula Atom}
      (hf : (𝐟, A) ∈ Γ) (hu : (𝐮, A) ∈ Γ) (ht : A ∈ Δ) : Derivation Γ Δ
  /-- The rule `¬i:t`. -/
  | notI {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A : Formula Atom} :
      Derivation (insert (𝐟, A) Γ) Δ →
      Derivation Γ (insert (¬A) Δ)
  /-- The rule `¬e:f`. -/
  | notEF {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A : Formula Atom} :
      Derivation (insert (𝐮, ¬A) Γ) (insert (¬A) Δ) →
      Derivation Γ (insert A Δ) →
      Derivation Γ Δ
  /-- The rule `¬e:*`. -/
  | notEU {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A : Formula Atom} :
      Derivation (insert (𝐟, ¬A) Γ) (insert (¬A) Δ) →
      Derivation (insert (𝐮, A) Γ) Δ →
      Derivation Γ Δ
  /-- The rule `∧i:t`. -/
  | andI {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation Γ (insert B Δ) →
      Derivation Γ (insert A Δ) →
      Derivation Γ (insert (A ∧ B) Δ)
  /-- The rule `∧e:f`. -/
  | andEF {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation (insert (𝐮, A ∧ B) Γ) (insert (A ∧ B) Δ) →
      Derivation (insert (𝐟, B) (insert (𝐟, A) Γ)) Δ →
      Derivation Γ Δ
  /-- The rule `∧e:*`. -/
  | andEU {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation (insert (𝐟, A ∧ B) Γ) (insert (A ∧ B) Δ) →
      Derivation (insert (𝐮, B) Γ) (insert B Δ) →
      Derivation (insert (𝐮, B) (insert (𝐮, A) Γ)) Δ →
      Derivation (insert (𝐮, A) Γ) (insert A Δ) →
      Derivation Γ Δ
  /-- The rule `∨i:t`. -/
  | orI {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation Γ (insert A (insert B Δ)) →
      Derivation Γ (insert (A ∨ B) Δ)
  /-- The rule `∨e:f`. -/
  | orEF {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation (insert (𝐮, A ∨ B) Γ) (insert (A ∨ B) Δ) →
      Derivation (insert (𝐟, B) Γ) Δ →
      Derivation (insert (𝐟, A) Γ) Δ →
      Derivation Γ Δ
  /-- The rule `∨e:*`. -/
  | orEU {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation (insert (𝐟, A ∨ B) Γ) (insert (A ∨ B) Δ) →
      Derivation (insert (𝐮, B) (insert (𝐟, B) Γ)) Δ →
      Derivation (insert (𝐮, B) (insert (𝐮, A) Γ)) Δ →
      Derivation (insert (𝐮, A) (insert (𝐟, A) Γ)) Δ →
      Derivation Γ Δ
  /-- The rule `→i:t`. -/
  | impI {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation (insert (𝐟, A) Γ) (insert B Δ) →
      Derivation Γ (insert (A → B) Δ)
  /-- The rule `→e:f`. -/
  | impEF {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation (insert (𝐮, A → B) Γ) (insert (A → B) Δ) →
      Derivation (insert (𝐟, B) Γ) Δ →
      Derivation Γ (insert A Δ) →
      Derivation Γ Δ
  /-- The rule `→e:*`. -/
  | impEU {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A B : Formula Atom} :
      Derivation (insert (𝐟, A → B) Γ) (insert (A → B) Δ) →
      Derivation (insert (𝐮, B) (insert (𝐟, B) Γ)) Δ →
      Derivation (insert (𝐮, B) (insert (𝐮, A) Γ)) Δ →
      Derivation (insert (𝐮, A) Γ) (insert A Δ) →
      Derivation Γ Δ

/-- A judgement `Γ ⊢ Δ`: a context together with a finite set of conclusions. -/
abbrev Judgement (Atom : Type u) := Ctx Atom × Finset (Formula Atom)

@[inherit_doc Judgement]
scoped notation Γ:60 " ⊢ " Δ => ((⟨Γ, Δ⟩ : Judgement _))

/-- Type tag for the natural deduction system for K3. -/
opaque ND : Type := Empty

/-- The natural deduction system for K3 as an inference system on judgements. -/
instance : InferenceSystem ND (Judgement Atom) where
  derivation J := Derivation J.1 J.2

/-! ### Satisfaction and validity of judgements -/

namespace Judgement

variable {v : Valuation Atom} {Γ Γ' : Ctx Atom} {Δ Δ' : Finset (Formula Atom)}

/-- A valuation satisfies the judgement `Γ ⊢ Δ` when it gives some assumption `(s, A)` in `Γ`
the value `s`, or makes some formula in `Δ` true. -/
def Satisfies (v : Valuation Atom) (J : Judgement Atom) : Prop :=
  Signed.Satisfies v J.1 ∨ ∃ A ∈ J.2, v.eval A = 𝐭

/-- A judgement is valid when every valuation satisfies it. -/
def Valid (J : Judgement Atom) : Prop := ∀ v : Valuation Atom, Satisfies v J

omit [DecidableEq Atom] in
theorem satisfies_iff :
    Satisfies v (Γ ⊢ Δ) ↔ Signed.Satisfies v Γ ∨ ∃ A ∈ Δ, v.eval A = 𝐭 := Iff.rfl

omit [DecidableEq Atom] in
theorem Satisfies.mono (h : Satisfies v (Γ ⊢ Δ)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    Satisfies v (Γ' ⊢ Δ') :=
  h.imp (·.mono hΓ) fun ⟨A, hA, hv⟩ => ⟨A, hΔ hA, hv⟩

omit [DecidableEq Atom] in
theorem Valid.mono (h : Valid (Γ ⊢ Δ)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : Valid (Γ' ⊢ Δ') :=
  fun v => (h v).mono hΓ hΔ

end Judgement

namespace Derivation

/-- A derivation whose conclusions are extended by a formula that is already among them. -/
def ofInsert {Γ : Ctx Atom} {Δ : Finset (Formula Atom)} {A : Formula Atom} (h : A ∈ Δ)
    (d : Derivation Γ (insert A Δ)) : Derivation Γ Δ :=
  Finset.insert_eq_of_mem h ▸ d

/-- Weakening is a derived rule: assumptions and conclusions may be added to a derivation. -/
def weaken {Γ Γ' : Ctx Atom} {Δ Δ' : Finset (Formula Atom)} (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    Derivation Γ Δ → Derivation Γ' Δ'
  | ass hf hu ht => ass (hΓ hf) (hΓ hu) (hΔ ht)
  | notI d =>
    ofInsert (hΔ (Finset.mem_insert_self _ _)) <| notI <|
      d.weaken (Finset.insert_subset_insert _ hΓ) ((Finset.subset_insert _ _).trans hΔ)
  | notEF d₁ d₂ =>
    notEF
      (d₁.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₂.weaken hΓ (Finset.insert_subset_insert _ hΔ))
  | notEU d₁ d₂ =>
    notEU
      (d₁.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₂.weaken (Finset.insert_subset_insert _ hΓ) hΔ)
  | andI d₁ d₂ =>
    have h := (Finset.subset_insert _ _).trans hΔ
    ofInsert (hΔ (Finset.mem_insert_self _ _)) <| andI
      (d₁.weaken hΓ (Finset.insert_subset_insert _ h))
      (d₂.weaken hΓ (Finset.insert_subset_insert _ h))
  | andEF d₁ d₂ =>
    andEF
      (d₁.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₂.weaken (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hΓ)) hΔ)
  | andEU d₁ d₂ d₃ d₄ =>
    andEU
      (d₁.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₂.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₃.weaken (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hΓ)) hΔ)
      (d₄.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
  | orI d =>
    have h := (Finset.subset_insert _ _).trans hΔ
    ofInsert (hΔ (Finset.mem_insert_self _ _)) <| orI <|
      d.weaken hΓ (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ h))
  | orEF d₁ d₂ d₃ =>
    orEF
      (d₁.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₂.weaken (Finset.insert_subset_insert _ hΓ) hΔ)
      (d₃.weaken (Finset.insert_subset_insert _ hΓ) hΔ)
  | orEU d₁ d₂ d₃ d₄ =>
    orEU
      (d₁.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₂.weaken (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hΓ)) hΔ)
      (d₃.weaken (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hΓ)) hΔ)
      (d₄.weaken (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hΓ)) hΔ)
  | impI d =>
    have h := (Finset.subset_insert _ _).trans hΔ
    ofInsert (hΔ (Finset.mem_insert_self _ _)) <| impI <|
      d.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ h)
  | impEF d₁ d₂ d₃ =>
    impEF
      (d₁.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₂.weaken (Finset.insert_subset_insert _ hΓ) hΔ)
      (d₃.weaken hΓ (Finset.insert_subset_insert _ hΔ))
  | impEU d₁ d₂ d₃ d₄ =>
    impEU
      (d₁.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))
      (d₂.weaken (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hΓ)) hΔ)
      (d₃.weaken (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hΓ)) hΔ)
      (d₄.weaken (Finset.insert_subset_insert _ hΓ) (Finset.insert_subset_insert _ hΔ))

end Derivation

end Cslib.Logic.Kleene.NaturalDeduction
