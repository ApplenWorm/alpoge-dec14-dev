import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import P.M83666
import P.M19748

open w403962.v724242
namespace w595962

open NumberField in
def w024036 (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : w158202) [NumberField K] (A : w440208 K) (σ : K →+* ℂ) (U : _)
    (t : Fin (w752377 A) → _) (u : _ →+ w511088 A σ),
    Module.finrank ℚ K ≤ b → w752377 A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : w745039 K) (E : w758628 w), n < E.p → w145920 A w) →
      w573454 (U := U) t u → P u.ker

end w595962
