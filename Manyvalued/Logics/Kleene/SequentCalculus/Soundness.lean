/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Manyvalued.Logics.Kleene.SequentCalculus.Basic

/-! # Soundness of the sequent calculus for K3

Every derivable sequent is valid: one half of Theorem 12 of [Multlog2024]. The proof is by
induction on the derivation, which may use the cut rule.

## Main results

- `Kleene.Derivation.valid`: the end-sequent of a derivation is valid.
- `Kleene.Sequent.valid_of_derivableIn`: a derivable sequent is valid.

## References

- [Multlog2024] MUltlog, *Analytic proof systems for Strong Kleene logic K₃*.
-/

@[expose] public section

universe u

namespace Cslib.Logic.Kleene

open InferenceSystem Sequent

variable {Atom : Type u} {Γ : Sequent Atom}

/-- Soundness: the end-sequent of a derivation is valid. -/
theorem Derivation.valid (d : Derivation Γ) : Sequent.Valid Γ := by
  intro v
  induction d with
  | ax A => cases h : v.eval A <;> simp [h]
  | weak s A _ ih => exact ih.mono (List.subset_cons_self _ _)
  | exch Δ _ ih => exact ih.mono (List.Perm.append_left Δ (.swap _ _ _)).subset
  | contr _ ih => exact ih.mono (by simp)
  | @cut Γ Δ s t A h _ _ ih₁ ih₂ =>
    rw [satisfies_cons] at ih₁ ih₂
    rw [satisfies_append]
    grind
  | notF _ ih => exact satisfies_notF_iff.2 ih
  | notU _ ih => exact satisfies_notU_iff.2 ih
  | notT _ ih => exact satisfies_notT_iff.2 ih
  | andF _ ih => exact satisfies_andF_iff.2 ih
  | andU _ _ _ ih₁ ih₂ ih₃ => exact satisfies_andU_iff.2 ⟨ih₁, ih₂, ih₃⟩
  | andT _ _ ih₁ ih₂ => exact satisfies_andT_iff.2 ⟨ih₁, ih₂⟩
  | orF _ _ ih₁ ih₂ => exact satisfies_orF_iff.2 ⟨ih₁, ih₂⟩
  | orU _ _ _ ih₁ ih₂ ih₃ => exact satisfies_orU_iff.2 ⟨ih₁, ih₂, ih₃⟩
  | orT _ ih => exact satisfies_orT_iff.2 ih
  | impF _ _ ih₁ ih₂ => exact satisfies_impF_iff.2 ⟨ih₁, ih₂⟩
  | impU _ _ _ ih₁ ih₂ ih₃ => exact satisfies_impU_iff.2 ⟨ih₁, ih₂, ih₃⟩
  | impT _ ih => exact satisfies_impT_iff.2 ih

/-- Soundness: a derivable sequent is valid. -/
theorem Sequent.valid_of_derivableIn (h : DerivableIn SC Γ) : Sequent.Valid Γ :=
  let ⟨d⟩ := h
  d.valid

end Cslib.Logic.Kleene
