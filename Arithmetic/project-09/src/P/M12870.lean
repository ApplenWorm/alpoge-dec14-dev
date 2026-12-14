module

public import P.M02596
import P.M94333

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace v359527
variable (Z : v359527)

theorem w845403 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : w733841 w142571.v818032 (Z.Δ ℓ)) {x x' : w142571 v642603} (hx : x.v818032)
    (hx' : x'.v818032) (ϑ : ℝ) : Z.Δ ℓ (w911996.v908891 x x' ϑ) = Z.J (w911996.v908891 x x' ϑ) := by
  rcases le_total 0 ϑ with w370961 | w370961
  · exact w083745.w487620 Z hℓ R hx hx' w370961
  · rw [w083745.w728233 (Z.model.w071617.w727006 ℓ hℓ) hx hx', w083745.w728233 Z.model.w727006 hx hx',
      w083745.w487620 Z hℓ R hx' hx (neg_nonneg.2 w370961)]
theorem w344248 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : w733841 w142571.v818032 (Z.Δ ℓ)) : w478303 w142571.v818032 (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.w845403 hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
theorem w111144 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : w733841 w142571.v818032 (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → w142571 v642603) (b : κ → ℝ) (hx : ∀ i, (x i).v818032) :
    R.T.v857391 (R.T.v609327 (v747052.Sub.v814383 v fun i => R.w617739 (x i) (b i))) =
      w322504.w553964 (w104239 v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [w083745.w904932, w083745.w917990, zero_add, w828466] using w083745.w630772 Z hℓ R (Z.w344248 hℓ R) v hx b

end v359527

end w357961
