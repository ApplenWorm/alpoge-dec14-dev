module
public import P.M94726
public import P.M69694

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

theorem w261455 (ha : w849085 n a) (hc : w849085 n c) (θ : ℝ≥0) {E E' : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E E')) :
    w080701.v036057 W θ (w255659 S n a E ⊞₂ w255659 S n c E') =
      w255659 S n (fun i μ => a i μ - θ) E ⊞₂ w255659 S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [w158941.w496677, w360789]
    exact w158941.w419353 S θ
  | succ j => exact w158941.w080295 S ha hc θ hE

end w883580.Cone
