/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Ebl2027.Logics.Kleene.SequentCalculus.Completeness

/-! # Decidability of the sequent calculus for K3

Validity of a sequent is decidable, since validity of a finite set of signed formulas is, by truth
tables (`Kleene.Signed.valid_iff_forall_extend`). By soundness and completeness, derivability is
decidable too.

## Main results

- `Decidable (Kleene.Sequent.Valid Γ)`, `Decidable (DerivableIn Kleene.SC Γ)`: validity and
  derivability are decidable.
-/

@[expose] public section

universe u

namespace Cslib.Logic

namespace Kleene

variable {Atom : Type u} [DecidableEq Atom]

open InferenceSystem

namespace Sequent

variable {Γ : Sequent Atom} {v : Valuation Atom}

instance : Decidable (Satisfies v Γ) := inferInstanceAs (Decidable (∃ p ∈ Γ, v.eval p.2 = p.1))

/-- Validity of a sequent is decidable. -/
instance : Decidable (Valid Γ) := decidable_of_iff _ valid_iff_signed.symm

/-- Derivability of a sequent is decidable. -/
instance : Decidable (DerivableIn SC Γ) := decidable_of_iff _ derivableIn_iff_valid.symm

end Sequent

end Kleene

end Cslib.Logic
