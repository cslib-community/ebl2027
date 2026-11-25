module

public import Cslib.Logics.Kleene.Basic

/-! # Smoke test: the truth tables of the paper

CSLib's `Kleene.Value` operations agree with the matrix for Strong Kleene logic in Definition 2 of
"Analytic Proof Systems for Strong Kleene logic K₃" (MUltlog, 2024), writing `f`, `*`, `t` for
`false`, `unknown`, `true`. The paper's implication is `aᶜ ⊔ b`.
-/

@[expose] public section

namespace Ebl2027

open Cslib.Logic.Kleene

/-- The implication of the paper's matrix, transcribed row by row from Definition 2. -/
def paperImp : Value → Value → Value
  | .false, _ => .true
  | .unknown, .true => .true
  | .unknown, _ => .unknown
  | .true, b => b

theorem paperImp_eq (a b : Value) : paperImp a b = aᶜ ⊔ b := by decide +revert

end Ebl2027
