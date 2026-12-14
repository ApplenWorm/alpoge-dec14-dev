module

public import P.M32126
import P.M39743

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

theorem v873289.w997410 (D : v873289 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → w131897 → ZMod p}
    (hE : w369767 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, w485894 p (γ α)) :
    w523772 (w381257 Finset.univ fun α => D.w173384 (γ α) (E α)) :=
  D.w275188 hγ hE hp
end w357961.w534253.w357961.w080701
