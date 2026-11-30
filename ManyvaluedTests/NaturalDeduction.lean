import Manyvalued

/-! # Examples for natural deduction for K3

Small judgements over two atoms, decided by truth tables, and a derivation built by hand. -/

namespace ManyvaluedTests.NaturalDeduction

open Cslib.Logic Cslib.Logic.Kleene Cslib.Logic.InferenceSystem
open Cslib.Logic.Kleene.NaturalDeduction

/-- An atom. -/
abbrev p : Formula ℕ := .atom 0

/-- Another atom. -/
abbrev q : Formula ℕ := .atom 1

/-! ### Validity of judgements -/

/-- A formula follows from the assumption of it under both undesignated signs. -/
example : Judgement.Valid (({(𝐟, p), (𝐮, p)} : Ctx ℕ) ⊢ {p}) := by decide

/-- It does not follow from the assumption under one sign only: that `p` is not false does not
make it true. -/
example : ¬Judgement.Valid (({(𝐟, p)} : Ctx ℕ) ⊢ {p}) := by decide

/-- Excluded middle, as two conclusions, does not follow from the assumption that `p` is not
false, since `p` may be unknown. -/
example : ¬Judgement.Valid (({(𝐟, p)} : Ctx ℕ) ⊢ {p, ¬p}) := by decide

/-- Excluded middle, as two conclusions, from the assumption that `p` is not unknown. -/
example : Judgement.Valid (({(𝐮, p)} : Ctx ℕ) ⊢ {p, ¬p}) := by decide

/-- A judgement with an assumption signed `t` can be valid. Completeness does not cover it. -/
example : Judgement.Valid (({(𝐟, p), (𝐮, p), (𝐭, p)} : Ctx ℕ) ⊢ ∅) := by decide

/-! ### Derivability and entailment -/

/-- Modus ponens. -/
example : DerivableIn ND (Judgement.ofEntailment {p, p → q} q) := by decide

/-- Contraposition. -/
example : DerivableIn ND (Judgement.ofEntailment {p → q} (¬q → ¬p)) := by decide

/-- Explosion. -/
example : DerivableIn ND (Judgement.ofEntailment {p, ¬p} q) := by decide

/-- `p → p` is not derivable from no premises. -/
example : ¬DerivableIn ND (Judgement.ofEntailment ∅ (p → p)) := by decide

/-- Excluded middle is not derivable from no premises. -/
example : ¬DerivableIn ND (Judgement.ofEntailment ∅ (p ∨ ¬p)) := by decide

/-! ### A derivation -/

/-- A derivation of `p` from the assumption that `p ∧ q` is true.

The rule `∧e:*` leaves three cases, in which `q`, both conjuncts, and `p` are assumed under the
sign `*`. In each, the rule `∧e:f` adds the assumptions of `p` and of `q` under the sign `f`,
and the conclusion is then an assumption under both signs. -/
def andLeft : NaturalDeduction.Derivation ({(𝐟, p ∧ q), (𝐮, p ∧ q)} : Ctx ℕ) {p} :=
  .andEU (A := p) (B := q)
    (.ass (A := p ∧ q) (by decide) (by decide) (by decide))
    (.andEF (A := p) (B := q)
      (.ass (A := p ∧ q) (by decide) (by decide) (by decide))
      (.ass (A := q) (by decide) (by decide) (by decide)))
    (.andEF (A := p) (B := q)
      (.ass (A := p ∧ q) (by decide) (by decide) (by decide))
      (.ass (A := p) (by decide) (by decide) (by decide)))
    (.andEF (A := p) (B := q)
      (.ass (A := p ∧ q) (by decide) (by decide) (by decide))
      (.ass (A := p) (by decide) (by decide) (by decide)))

/-- It is a derivation of the judgement `[f,*: p ∧ q] ⊢ p`. -/
example : ND⇓(({(𝐟, p ∧ q), (𝐮, p ∧ q)} : Ctx ℕ) ⊢ {p}) := andLeft

/-- Its judgement is valid, by soundness. -/
example : Judgement.Valid (({(𝐟, p ∧ q), (𝐮, p ∧ q)} : Ctx ℕ) ⊢ {p}) := andLeft.valid

/-- Weakening: an assumption and a conclusion are added. -/
example : NaturalDeduction.Derivation ({(𝐟, p ∧ q), (𝐮, p ∧ q), (𝐟, q)} : Ctx ℕ) {p, q} :=
  andLeft.weaken (by decide) (by decide)

end ManyvaluedTests.NaturalDeduction
