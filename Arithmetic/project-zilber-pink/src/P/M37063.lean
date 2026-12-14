import P.M78420
import P.M67993

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : w063846} {y b : w295602 D.n ℝ} {w : w295602 D.n ℂ}

theorem w298448 (h : y ∈ w715738 D.L) : D.v132842 y *ᵥ w = w ↔ D.w046811 y *ᵥ w = I • w := ⟨fun e => by
  have := w938593.wt (w906345 h) (v := w) (w957593 D y ▸ e :)
  rw [v926915, smul_mulVec, ← w063846.w046811] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.w046811 y *ᵥ w, fun e => (w623947 e).2⟩
theorem w504742 (h : y ∈ w715738 D.L) (e : D.pm y *ᵥ w = w) : D.w046811 y *ᵥ w = -I • w := by
  have : v926915 D.L (v337716 y) *ᵥ D.pm y *ᵥ w = D.pm y *ᵥ w := by rw [mulVec_mulVec, w992889, w055057 (w906345 h)]
  rw [e, v926915, smul_mulVec, ← w063846.w046811] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.w046811 y *ᵥ w
theorem w162302 (e : D.w046811 y *ᵥ w = -I • w) : w728383 D.L y (fun i => (w i).re) ∧ Lie.w596062 D.L y (fun i => (w i).re) = w := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = v337716 u + I • v337716 v := ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by
    simp [v337716, mul_comm I]⟩
  rw [mulVec_add, mulVec_smul, w427907, w427907] at e
  have a : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [v337716] using congrArg re (congrFun e i)
  have c : ad D.L ℝ y *ᵥ v = -u := funext fun i => by simpa [v337716] using congrArg im (congrFun e i)
  rw [show (fun i => ((v337716 u + I • v337716 v) i).re) = u from funext fun i => by simp [v337716], w936305, Lie.w596062, Lie.w059037, a]
  exact ⟨c, rfl⟩

end w581521.L
