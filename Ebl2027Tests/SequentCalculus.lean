import Ebl2027

/-! # Examples for the sequent calculus for K3

Small sequents and entailments over two atoms, decided by truth tables, and a derivation built by
hand. -/

namespace Ebl2027Tests

open Cslib.Logic Cslib.Logic.Kleene Cslib.Logic.InferenceSystem

/-- An atom. -/
abbrev p : Formula ℕ := .atom 0

/-- Another atom. -/
abbrev q : Formula ℕ := .atom 1

/-! ### Validity and derivability of sequents -/

/-- An axiom is valid. -/
example : Sequent.Valid ({(𝐟, p), (𝐮, p), (𝐭, p)} : Sequent ℕ) := by decide

/-- An atom under only two signs is not valid. -/
example : ¬Sequent.Valid ({(𝐟, p), (𝐭, p)} : Sequent ℕ) := by decide

/-- Excluded middle is not valid. -/
example : ¬Sequent.Valid ({(𝐭, p ∨ ¬p)} : Sequent ℕ) := by decide

/-- Excluded middle is never false. -/
example : Sequent.Valid ({(𝐮, p ∨ ¬p), (𝐭, p ∨ ¬p)} : Sequent ℕ) := by decide

/-- A contradiction is never true: `[f,*: p ∧ ¬p]` is derivable. -/
example : DerivableIn SC ({(𝐟, p ∧ ¬p), (𝐮, p ∧ ¬p)} : Sequent ℕ) := by decide

/-- But a contradiction is not always false: `[f: p ∧ ¬p]` is not derivable, since `p ∧ ¬p` is
unknown when `p` is. -/
example : ¬DerivableIn SC ({(𝐟, p ∧ ¬p)} : Sequent ℕ) := by decide

/-- The sequent `[f,*: p, p → q], [t: q]` for modus ponens is derivable. -/
example : DerivableIn SC (Sequent.ofEntailment {p, p → q} q) := by decide

/-! ### Entailment -/

/-- Modus ponens. -/
example : Entails (↑({p, p → q} : Finset (Formula ℕ))) q := by decide

/-- Contraposition. -/
example : Entails (↑({p → q} : Finset (Formula ℕ))) (¬q → ¬p) := by decide

/-- Explosion. -/
example : Entails (↑({p, ¬p} : Finset (Formula ℕ))) q := by decide

/-- `p → p` does not follow from no premises. -/
example : ¬Entails (↑(∅ : Finset (Formula ℕ))) (p → p) := by decide

/-- The deduction theorem fails: `p` entails `p`. -/
example : Entails (↑({p} : Finset (Formula ℕ))) p := by decide

/-! ### A derivation -/

/-- A derivation of `[f: p, ¬p], [*: p]`, by the derived rule `¬:f` from an axiom. -/
def notExample : Derivation (({(𝐟, p), (𝐮, p)} : Sequent ℕ) ⨾ 𝐟 ∶ ¬p) :=
  .notF (.weak (by decide) (.ax p))

--example : notExample.CutFree := Derivation.CutFree.notF (by simp [Derivation.CutFree])

/-- Its end-sequent is valid, by soundness. -/
example : Sequent.Valid (({(𝐟, p), (𝐮, p)} : Sequent ℕ) ⨾ 𝐟 ∶ ¬p) := notExample.valid

end Ebl2027Tests
