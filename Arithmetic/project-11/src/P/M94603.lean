import P.M96119
import P.M74360

section

noncomputable section
namespace w403962.w322274.v131027
open Module w351061 Filter w322274.v786994

def v485645 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

def w110534 : Prop := (∀ w x, v485645 w x = w440787 w x) ∧ (∀ q, IsNonarchimedean (v485645 (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (w440787 w x)).Finite ∧ ∑ᶠ w,
    Real.log (w440787 w x) = 0 ∧ ∑ᶠ w, |Real.log (w440787 w x)| ≤ 2 * ht x

end w403962.w322274.v131027
