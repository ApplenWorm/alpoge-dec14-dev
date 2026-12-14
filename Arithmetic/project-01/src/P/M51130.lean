import Mathlib
import P.M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P.w171634

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem w240479 {u : ℂ} (hu : u ∈ v017302) : ‖w221971 u‖ < 1 := by
  rw [w682405, ← Real.exp_zero]
  have h : 0 < u.im := hu
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

theorem w657218 {u : ℂ} (hu : u ∈ v017302) : w221971 u ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball, dist_zero_right] using w240479 hu

theorem w511360 {n : ℕ} (P : w558414 n) {u : ℂ} (hu : u ∈ v017302) (k : Fin n) :
    P.w253539 ≤ (P.β u k).im := by
  have h1 := P.w134588 k (w221971 u) (w657218 hu)
  have h2 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hu)
  simp only [w558414.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero]
  linarith

theorem w857373 {n : ℕ} (P : w558414 n) {u : ℂ} (hu : u ∈ v017302) (k : Fin n) : P.β u k ∈ v017302 :=
  lt_of_lt_of_le P.w973946 (w511360 P hu k)

theorem w523531 (γ : SL(2, ℤ)) (τ : ℍ) : w091073 γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [w091073]

theorem w832631 (hJ1 : w585370) (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ v017302) : w478872 (w091073 γ w) = w478872 w := by
  let τ : ℍ := ⟨w, hw⟩
  have hτ : (τ : ℂ) = w := rfl
  have h := w523531 γ τ
  rw [hτ] at h
  rw [h, w018188, (hJ1.2.1 γ τ).1, ← w018188, hτ]

theorem w732839 (hJ1 : w585370) {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : ∀ k, z k ∈ v017302) :
    w289926 (v089970 γ z) = w289926 z := by
  funext k
  exact w832631 hJ1 (γ k) (hz k)

end w099071.P.w171634
