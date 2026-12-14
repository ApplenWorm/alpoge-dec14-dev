import Mathlib
import P.M33870
import P.M20871

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

open scoped Classical in
def w305961 {K : Type} [Field K] [NumberField K] (c : w043154 K) (M : Type) [Field M]
    [NumberField M] : Prop :=
  ∃ f E g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ E ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.v137734 then s - 1 else 1) * c.w040367 s) ∧
    (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s * g s = E s * ((s - 1) * dedekindZeta M s)

end

end v648205.w538264
