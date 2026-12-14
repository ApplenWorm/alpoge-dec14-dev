import P.M78877

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304
variable (F : ℕ → ℕ)
def w026662 : Prop := w133799 fun T m R => ∀ (ξ x : T.X) (g h : T.R), v893965 ξ → h ∈ T.v062926 m.Γ → T.ev x h ≠ 0 →
  w816339 ℂ R (w594299 m ξ) (T.ev ξ g / T.ev ξ h) → w816339 ℂ (F R) (w594299 m x) (T.ev x g / T.ev x h)
def w785269 : Prop := w133799 fun T m R => ∀ x I τ f b, w220291 m R x → T.ev x (m.z (I 0) * m.J I) ≠ 0 → w268332 m x I τ → v785579 m R f →
  w123946 (F R) (MvPowerSeries.coeff (.single b 1) (τ f))
def w681056 : Prop := ∀ (T : w534253) (m : T.w558391) R (E : Finset T.R), (∀ f ∈ E, v785579 m R f) →
  ∃ A, w243304.v080436 m A ∧ (∀ f ∈ E, f ∈ T.v062926 A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card

end w399838.M
