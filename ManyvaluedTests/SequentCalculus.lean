import Manyvalued

/-! # Examples for the sequent calculus for K3

Small sequents and entailments over two atoms, decided by truth tables, and a derivation built by
hand. -/

namespace ManyvaluedTests

open Cslib.Logic Cslib.Logic.Kleene Cslib.Logic.InferenceSystem

/-- An atom. -/
abbrev p : Formula ℕ := .atom 0

/-- Another atom. -/
abbrev q : Formula ℕ := .atom 1

/-! ### Validity and derivability of sequents

A sequent is written as a list, whose head is the rightmost formula of [Multlog2024]:
`[(𝐭, p), (𝐟, p)]` is the sequent `[f: p], [t: p]`. -/

/-- An axiom is valid. -/
example : Sequent.Valid ([(𝐭, p), (𝐮, p), (𝐟, p)] : Sequent ℕ) := by decide

/-- An atom under only two signs is not valid. -/
example : ¬Sequent.Valid ([(𝐭, p), (𝐟, p)] : Sequent ℕ) := by decide

/-- Excluded middle is not valid. -/
example : ¬Sequent.Valid ([(𝐭, p ∨ ¬p)] : Sequent ℕ) := by decide

/-- Excluded middle is never false. -/
example : Sequent.Valid ([(𝐭, p ∨ ¬p), (𝐮, p ∨ ¬p)] : Sequent ℕ) := by decide

/-- A contradiction is never true: `[f,*: p ∧ ¬p]` is derivable. -/
example : DerivableIn SC ([(𝐮, p ∧ ¬p), (𝐟, p ∧ ¬p)] : Sequent ℕ) := by decide

/-- But a contradiction is not always false: `[f: p ∧ ¬p]` is not derivable, since `p ∧ ¬p` is
unknown when `p` is. -/
example : ¬DerivableIn SC ([(𝐟, p ∧ ¬p)] : Sequent ℕ) := by decide

/-- Derivability does not depend on the order of the signed formulas, or on repetitions. -/
example : DerivableIn SC ([(𝐮, p), (𝐭, p), (𝐟, p), (𝐭, p)] : Sequent ℕ) := by decide

/-- The sequent `[f,*: p, p → q], [t: q]` for modus ponens is derivable. -/
example : DerivableIn SC (Sequent.ofEntailment [p, p → q] q) := by decide

/-! ### Entailment -/

/-- Modus ponens. -/
example : Entails (↑({p, p → q} : Finset (Formula ℕ))) q := by decide

/-- Modus ponens, from a list of premises. -/
example : Entails {B | B ∈ [p, p → q]} q := by decide

/-- Contraposition. -/
example : Entails (↑({p → q} : Finset (Formula ℕ))) (¬q → ¬p) := by decide

/-- Explosion. -/
example : Entails (↑({p, ¬p} : Finset (Formula ℕ))) q := by decide

/-- `p → p` does not follow from no premises. -/
example : ¬Entails (↑(∅ : Finset (Formula ℕ))) (p → p) := by decide

/-- The deduction theorem fails: `p` entails `p`. -/
example : Entails (↑({p} : Finset (Formula ℕ))) p := by decide

/-! ### Derivations -/

/-- A derivation of `[f: p], [*: p], [f: ¬p]`, by the rule `¬:f` from an axiom. -/
def notExample : Derivation ([(𝐟, ¬p), (𝐮, p), (𝐟, p)] : Sequent ℕ) :=
  .notF (.ax p)

example : notExample.CutFree := by simp [notExample, Derivation.CutFree]

/-- Its end-sequent is valid, by soundness. -/
example : Sequent.Valid ([(𝐟, ¬p), (𝐮, p), (𝐟, p)] : Sequent ℕ) := notExample.valid

/-! ### The structural rules -/

/-- Weakening adds a signed formula. -/
example : Derivation ([(𝐭, q), (𝐭, p), (𝐮, p), (𝐟, p)] : Sequent ℕ) :=
  .weak 𝐭 q (.ax p)

/-- Exchange swaps the two signed formulas at the head. -/
example : Derivation ([(𝐮, p), (𝐭, p), (𝐟, p)] : Sequent ℕ) :=
  .exch [] (.ax p)

/-- Exchange swaps two signed formulas further in, past the part `[t: p]` left in place. -/
example : Derivation ([(𝐭, p), (𝐟, p), (𝐮, p)] : Sequent ℕ) :=
  .exch [(𝐭, p)] (.ax p)

/-- Contraction merges a repeated signed formula. -/
example : Derivation ([(𝐭, p), (𝐮, p), (𝐟, p)] : Sequent ℕ) :=
  .contr (.weak 𝐭 p (.ax p))

/-- Cut on `p`, under the signs `f` and `*`, from two derivations of `[f: p], [*: p], [t: p]`
with the cut formula moved to the head by exchanges. -/
def cutExample : Derivation ([(𝐭, p), (𝐟, p), (𝐭, p), (𝐮, p)] : Sequent ℕ) :=
  .cut p (s := 𝐟) (t := 𝐮) (by decide)
    (.exch [] (.exch [(𝐭, p)] (.ax p)))
    (.exch [] (.ax p))

example : ¬cutExample.CutFree := by simp [cutExample, Derivation.CutFree]

/-- Its end-sequent has a cut-free derivation, by cut elimination. -/
example : ∃ d : Derivation ([(𝐭, p), (𝐟, p), (𝐭, p), (𝐮, p)] : Sequent ℕ), d.CutFree :=
  cutExample.exists_cutFree

/-- A permutation of an axiom has a cut-free derivation. -/
example : ∃ d : Derivation ([(𝐟, p), (𝐮, p), (𝐭, p)] : Sequent ℕ), d.CutFree :=
  Derivation.exists_cutFree_of_perm (by decide) ⟨.ax p, by simp [Derivation.CutFree]⟩

end ManyvaluedTests
