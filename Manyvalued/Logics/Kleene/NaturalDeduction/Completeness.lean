/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Manyvalued.Logics.Kleene.NaturalDeduction.Soundness
public import Manyvalued.Logics.Kleene.SequentCalculus.Compactness
public import Manyvalued.Logics.Kleene.SequentCalculus.Decidability

/-! # Completeness of natural deduction for K3

Every valid judgement whose assumptions are signed `f` or `*` is derivable: the other half of
Theorem 23 of [Multlog2024].

The proof goes through the sequent calculus. A sequent is read as a judgement, with its formulas
signed `f` or `*` as the assumptions and its formulas signed `t` as the conclusions. A cut-free
derivation of the sequent is then translated rule by rule: a rule for the sign `t` is the
introduction rule, and a rule for the sign `f` or `*` is the elimination rule for that sign, with
its major premise an assumption. A sequent is a list, and the assumptions and conclusions of a
judgement are finite sets, so the structural rules of the sequent calculus are translated by
weakening. Completeness of natural deduction follows from the completeness of the sequent
calculus without cut.

## Main definitions

- `Kleene.NaturalDeduction.assumptions`, `Kleene.NaturalDeduction.conclusions`: the assumptions
  and the conclusions of the judgement that a sequent stands for.
- `Kleene.NaturalDeduction.Judgement.toSigned`: the signed formulas of a judgement.
- `Kleene.NaturalDeduction.Judgement.ofEntailment`: the judgement `[f,*: Δ] ⊢ A`.

## Main results

- `Kleene.NaturalDeduction.derivableIn_of_cutFree`: the judgement of a sequent with a cut-free
  derivation is derivable.
- `Kleene.NaturalDeduction.derivableIn_iff_valid`: a judgement whose assumptions are signed `f`
  or `*` is derivable if and only if it is valid ([Multlog2024], Theorem 23).
- `Kleene.NaturalDeduction.derivableIn_iff_derivableIn_sc`: the judgement of a sequent is
  derivable if and only if the sequent is derivable in the sequent calculus.
- `Kleene.NaturalDeduction.derivableIn_ofEntailment_iff`: `Δ` entails `A` if and only if
  `[f,*: Δ] ⊢ A` is derivable ([Multlog2024], Corollary 24).
- `Kleene.NaturalDeduction.entails_iff_exists_derivableIn`: strong completeness, for consequence
  from arbitrarily many premises.

## Implementation notes

The side condition on the assumptions in `derivableIn_iff_valid` is needed for completeness only.
A formula signed `t` may occur among the assumptions, where no rule uses it, although it counts
towards validity.

## References

- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
- [BaazFermullerZach1993b] M. Baaz, C. G. Fermüller, R. Zach, *Systematic construction of natural
  deduction systems for many-valued logics*.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene.NaturalDeduction

open InferenceSystem

variable {Atom : Type u} [DecidableEq Atom]

/-! ### Sequents as judgements -/

/-- The assumptions of the judgement of a sequent: its signed formulas not signed `t`. -/
def assumptions (S : Sequent Atom) : Ctx Atom := S.toFinset.filter (·.1 ≠ 𝐭)

/-- The conclusions of the judgement of a sequent: its formulas signed `t`. -/
def conclusions (S : Sequent Atom) : Finset (Formula Atom) :=
  (S.toFinset.filter (·.1 = 𝐭)).image Prod.snd

variable {S S' : Sequent Atom} {s : Value} {A B : Formula Atom}

@[simp]
theorem mem_assumptions {p : SignedFormula Atom} : p ∈ assumptions S ↔ p ∈ S ∧ p.1 ≠ 𝐭 := by
  simp [assumptions]

@[simp]
theorem mem_conclusions : A ∈ conclusions S ↔ (𝐭, A) ∈ S := by
  simp [conclusions]

theorem assumptions_mono (h : S ⊆ S') : assumptions S ⊆ assumptions S' := fun _ hp =>
  mem_assumptions.2 ⟨h (mem_assumptions.1 hp).1, (mem_assumptions.1 hp).2⟩

theorem conclusions_mono (h : S ⊆ S') : conclusions S ⊆ conclusions S' := fun _ hA =>
  mem_conclusions.2 (h (mem_conclusions.1 hA))

theorem assumptions_cons_false : assumptions ((𝐟, A) :: S) = insert (𝐟, A) (assumptions S) := by
  simp [assumptions, Finset.filter_insert]

theorem assumptions_cons_unknown : assumptions ((𝐮, A) :: S) = insert (𝐮, A) (assumptions S) := by
  simp [assumptions, Finset.filter_insert]

theorem assumptions_cons_true : assumptions ((𝐭, A) :: S) = assumptions S := by
  simp [assumptions, Finset.filter_insert]

theorem conclusions_cons_false : conclusions ((𝐟, A) :: S) = conclusions S := by
  simp [conclusions, Finset.filter_insert]

theorem conclusions_cons_unknown : conclusions ((𝐮, A) :: S) = conclusions S := by
  simp [conclusions, Finset.filter_insert]

theorem conclusions_cons_true : conclusions ((𝐭, A) :: S) = insert A (conclusions S) := by
  simp [conclusions, Finset.filter_insert]

/-! ### Translation of cut-free derivations -/

/-- Rewrites the assumptions and conclusions of a sequent extended by signed formulas. -/
local macro "judgement_simp" " at " hs:(ppSpace colGt ident)+ : tactic => `(tactic|
  simp only [assumptions_cons_false, assumptions_cons_unknown, assumptions_cons_true,
    conclusions_cons_false, conclusions_cons_unknown, conclusions_cons_true] at $hs* ⊢)

/-- The judgement of a sequent with a cut-free derivation is derivable in natural deduction.

A rule of the sequent calculus for the sign `t` is translated by the introduction rule. A rule
for the sign `f` or `*` is translated by the elimination rule for that sign, whose major premise
is an assumption, since the principal formula is then among the assumptions under that sign. -/
theorem derivableIn_of_cutFree (d : Kleene.Derivation S) (h : d.CutFree) :
    DerivableIn ND (assumptions S ⊢ conclusions S) := by
  induction d with
  | ax A => exact ⟨.ass (A := A) (by simp) (by simp) (by simp)⟩
  | @weak Γ s A _ ih =>
    obtain ⟨e⟩ := ih h
    have hsub : Γ ⊆ ((s, A) :: Γ) := List.subset_cons_self _ _
    exact ⟨e.weaken (assumptions_mono hsub) (conclusions_mono hsub)⟩
  | @exch Γ Δ p q _ ih =>
    obtain ⟨e⟩ := ih h
    have hsub : Δ ++ p :: q :: Γ ⊆ Δ ++ q :: p :: Γ :=
      (List.Perm.append_left Δ (.swap _ _ _)).subset
    exact ⟨e.weaken (assumptions_mono hsub) (conclusions_mono hsub)⟩
  | @contr Γ s A _ ih =>
    obtain ⟨e⟩ := ih h
    have hsub : ((s, A) :: (s, A) :: Γ) ⊆ ((s, A) :: Γ) := by simp
    exact ⟨e.weaken (assumptions_mono hsub) (conclusions_mono hsub)⟩
  | cut => exact h.elim
  | @notF Γ A _ ih =>
    have ih := ih h
    judgement_simp at ih
    obtain ⟨e⟩ := ih
    exact ⟨.notEF (A := A) (.ass (A := ¬A) (by simp) (by simp) (by simp))
      (e.weaken (by grind) (by grind))⟩
  | @notU Γ A _ ih =>
    have ih := ih h
    judgement_simp at ih
    obtain ⟨e⟩ := ih
    exact ⟨.notEU (A := A) (.ass (A := ¬A) (by simp) (by simp) (by simp))
      (e.weaken (by grind) (by grind))⟩
  | @notT Γ A _ ih =>
    have ih := ih h
    judgement_simp at ih
    obtain ⟨e⟩ := ih
    exact ⟨.notI e⟩
  | @andF Γ A B _ ih =>
    have ih := ih h
    judgement_simp at ih
    obtain ⟨e⟩ := ih
    exact ⟨.andEF (A := A) (B := B) (.ass (A := A ∧ B) (by simp) (by simp) (by simp))
      (e.weaken (by grind) (by grind))⟩
  | @andU Γ A B _ _ _ ih₁ ih₂ ih₃ =>
    have ih₁ := ih₁ h.1
    have ih₂ := ih₂ h.2.1
    have ih₃ := ih₃ h.2.2
    judgement_simp at ih₁ ih₂ ih₃
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    obtain ⟨e₃⟩ := ih₃
    exact ⟨.andEU (A := A) (B := B) (.ass (A := A ∧ B) (by simp) (by simp) (by simp))
      (e₁.weaken (by grind) (by grind))
      (e₂.weaken (by grind) (by grind))
      (e₃.weaken (by grind) (by grind))⟩
  | @andT Γ A B _ _ ih₁ ih₂ =>
    have ih₁ := ih₁ h.1
    have ih₂ := ih₂ h.2
    judgement_simp at ih₁ ih₂
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨.andI e₁ e₂⟩
  | @orF Γ A B _ _ ih₁ ih₂ =>
    have ih₁ := ih₁ h.1
    have ih₂ := ih₂ h.2
    judgement_simp at ih₁ ih₂
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨.orEF (A := A) (B := B) (.ass (A := A ∨ B) (by simp) (by simp) (by simp))
      (e₁.weaken (by grind) (by grind))
      (e₂.weaken (by grind) (by grind))⟩
  | @orU Γ A B _ _ _ ih₁ ih₂ ih₃ =>
    have ih₁ := ih₁ h.1
    have ih₂ := ih₂ h.2.1
    have ih₃ := ih₃ h.2.2
    judgement_simp at ih₁ ih₂ ih₃
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    obtain ⟨e₃⟩ := ih₃
    exact ⟨.orEU (A := A) (B := B) (.ass (A := A ∨ B) (by simp) (by simp) (by simp))
      (e₁.weaken (by grind) (by grind))
      (e₂.weaken (by grind) (by grind))
      (e₃.weaken (by grind) (by grind))⟩
  | @orT Γ A B _ ih =>
    have ih := ih h
    judgement_simp at ih
    obtain ⟨e⟩ := ih
    exact ⟨.orI (A := A) (B := B) (Δ := conclusions Γ)
      (e.weaken (by grind) (by grind))⟩
  | @impF Γ A B _ _ ih₁ ih₂ =>
    have ih₁ := ih₁ h.1
    have ih₂ := ih₂ h.2
    judgement_simp at ih₁ ih₂
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨.impEF (A := A) (B := B) (.ass (A := A → B) (by simp) (by simp) (by simp))
      (e₁.weaken (by grind) (by grind))
      (e₂.weaken (by grind) (by grind))⟩
  | @impU Γ A B _ _ _ ih₁ ih₂ ih₃ =>
    have ih₁ := ih₁ h.1
    have ih₂ := ih₂ h.2.1
    have ih₃ := ih₃ h.2.2
    judgement_simp at ih₁ ih₂ ih₃
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    obtain ⟨e₃⟩ := ih₃
    exact ⟨.impEU (A := A) (B := B) (.ass (A := A → B) (by simp) (by simp) (by simp))
      (e₁.weaken (by grind) (by grind))
      (e₂.weaken (by grind) (by grind))
      (e₃.weaken (by grind) (by grind))⟩
  | @impT Γ A B _ ih =>
    have ih := ih h
    judgement_simp at ih
    obtain ⟨e⟩ := ih
    exact ⟨.impI e⟩

/-! ### Completeness -/

namespace Judgement

variable {Γ : Ctx Atom} {Δ : Finset (Formula Atom)}

/-- The signed formulas of a judgement: its assumptions, together with its conclusions signed
`t`. -/
def toSigned (J : Judgement Atom) : Finset (SignedFormula Atom) := J.1 ∪ J.2.image (Prod.mk 𝐭)

/-- A judgement is valid if and only if its finite set of signed formulas is. -/
theorem valid_toSigned_iff {J : Judgement Atom} : Signed.Valid J.toSigned ↔ Valid J := by
  refine forall_congr' fun v => ?_
  simp [toSigned, Satisfies, Signed.Satisfies, or_and_right, exists_or]

/-- Completeness: a valid judgement whose assumptions are signed `f` or `*` is derivable. -/
theorem Valid.derivableIn (h : Valid (Γ ⊢ Δ)) (hΓ : ∀ p ∈ Γ, p.1 ≠ 𝐭) :
    DerivableIn ND (Γ ⊢ Δ) := by
  -- A sequent with the signed formulas of the judgement, listed in some order.
  have hvalid : Sequent.Valid (toSigned (Γ ⊢ Δ)).toList :=
    Sequent.valid_iff_signed.2 (by rw [Finset.toList_toFinset]; exact valid_toSigned_iff.2 h)
  obtain ⟨d, hd⟩ := hvalid.exists_cutFree
  obtain ⟨e⟩ := derivableIn_of_cutFree d hd
  refine ⟨e.weaken (fun p hp => ?_) (fun A hA => ?_)⟩
  · simp only [toSigned, mem_assumptions, Finset.mem_toList, Finset.mem_union,
      Finset.mem_image] at hp
    grind
  · simp only [toSigned, mem_conclusions, Finset.mem_toList, Finset.mem_union,
      Finset.mem_image] at hA
    grind

end Judgement

open Judgement

variable {Γ : Ctx Atom} {Δ : Finset (Formula Atom)}

/-- A judgement whose assumptions are signed `f` or `*` is derivable if and only if it is valid
([Multlog2024], Theorem 23). -/
theorem derivableIn_iff_valid (hΓ : ∀ p ∈ Γ, p.1 ≠ 𝐭) :
    DerivableIn ND (Γ ⊢ Δ) ↔ Valid (Γ ⊢ Δ) :=
  ⟨valid_of_derivableIn, fun h => h.derivableIn hΓ⟩

/-- The judgement of a sequent is valid if and only if the sequent is. -/
theorem valid_assumptions_conclusions_iff :
    Valid (assumptions S ⊢ conclusions S) ↔ Sequent.Valid S := by
  refine forall_congr' fun v => ?_
  change (Signed.Satisfies v (assumptions S) ∨ ∃ A ∈ conclusions S, v.eval A = 𝐭) ↔ _
  simp only [Signed.Satisfies, Sequent.Satisfies, mem_assumptions, mem_conclusions]
  constructor
  · rintro (⟨p, ⟨hp, -⟩, hv⟩ | ⟨A, hA, hv⟩)
    · exact ⟨p, hp, hv⟩
    · exact ⟨(𝐭, A), hA, hv⟩
  · rintro ⟨⟨s, A⟩, hp, hv⟩
    by_cases hs : s = 𝐭
    · subst hs
      exact .inr ⟨A, hp, hv⟩
    · exact .inl ⟨(s, A), ⟨hp, hs⟩, hv⟩

/-- The judgement of a sequent is derivable in natural deduction if and only if the sequent is
derivable in the sequent calculus. -/
theorem derivableIn_iff_derivableIn_sc :
    DerivableIn ND (assumptions S ⊢ conclusions S) ↔ DerivableIn SC S := by
  rw [derivableIn_iff_valid fun p hp => (mem_assumptions.1 hp).2,
    valid_assumptions_conclusions_iff, Sequent.derivableIn_iff_valid]

/-! ### Entailment -/

namespace Judgement

variable {Δ : Finset (Formula Atom)} {A : Formula Atom}

/-- The judgement `[f,*: Δ] ⊢ A`: the conclusion `A` from each premise in `Δ` signed with `false`
and with `unknown`, that is, from the assumption that each premise is true. -/
def ofEntailment (Δ : Finset (Formula Atom)) (A : Formula Atom) : Judgement Atom :=
  (Δ.image (Prod.mk 𝐟) ∪ Δ.image (Prod.mk 𝐮)) ⊢ {A}

theorem toSigned_ofEntailment : (ofEntailment Δ A).toSigned = Signed.ofEntailment Δ A := by
  ext p
  simp [toSigned, ofEntailment, Signed.ofEntailment]

/-- `Δ` entails `A` if and only if the judgement `[f,*: Δ] ⊢ A` is valid. -/
theorem valid_ofEntailment_iff : Valid (ofEntailment Δ A) ↔ Entails (↑Δ) A := by
  rw [← valid_toSigned_iff, toSigned_ofEntailment, Signed.valid_ofEntailment_iff]

end Judgement

variable {A : Formula Atom}

/-- `Δ` entails `A` if and only if the judgement `[f,*: Δ] ⊢ A` is derivable
([Multlog2024], Corollary 24). -/
theorem derivableIn_ofEntailment_iff :
    DerivableIn ND (ofEntailment Δ A) ↔ Entails (↑Δ) A := by
  rw [← valid_ofEntailment_iff]
  refine derivableIn_iff_valid fun p hp => ?_
  simp only [Finset.mem_union, Finset.mem_image] at hp
  grind

/-- Strong completeness: `Γ` entails `A` if and only if the judgement `[f,*: Δ] ⊢ A` is derivable
for some finite subset `Δ` of `Γ`. -/
theorem entails_iff_exists_derivableIn {Γ : Set (Formula Atom)} :
    Entails Γ A ↔ ∃ Δ : Finset (Formula Atom), ↑Δ ⊆ Γ ∧ DerivableIn ND (ofEntailment Δ A) := by
  simp only [derivableIn_ofEntailment_iff]
  exact entails_iff_exists_finset

/-! ### Decidability -/

/-- Validity of a judgement is decidable. -/
instance (J : Judgement Atom) : Decidable (Valid J) :=
  decidable_of_iff _ valid_toSigned_iff

/-- Derivability of the judgement `[f,*: Δ] ⊢ A` is decidable. -/
instance (Δ : Finset (Formula Atom)) (A : Formula Atom) :
    Decidable (DerivableIn ND (ofEntailment Δ A)) :=
  decidable_of_iff _ derivableIn_ofEntailment_iff.symm

end Cslib.Logic.Kleene.NaturalDeduction
