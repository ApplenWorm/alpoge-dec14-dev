import Mathlib
import P.M11339
import P.M16718
import P.M78620
import P.M61465
import P.M11891

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w112753

open Metric

theorem w879117 {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ r η h : ℝ) (w065344 ζ : ℂ)
    (w280036 : Finset ℂ) (w305471 : ℂ → ℂ) (U : Set ℂ) (hρ : 0 < ρ) (hθ : 0 < v384309 μ κ)
    (w212041 : v384309 μ κ ≤ 1 / 16) (hr : 0 < r) (w807921 : r ≤ 1 / 4) (hη : 0 < η) (hh : 0 < h)
    (w187731 : ∀ a α, P a α → ∀ z ∈ ball w065344 (v384309 μ κ * ρ), w214664 μ κ ρ (fun z => c a z α) z)
    (w579418 : ∀ a α, ¬ P a α → ∀ z ∈ ball w065344 (3 * ρ), c a z α = 0)
    (w030438 : ∀ a, ∃ α, P a α)
    (w822317 : ∀ a α z, P a α → z ∈ ball w065344 (v384309 μ κ * ρ) → c a z α = 0 → z ∈ w280036)
    (w862813 : ∀ u, ∀ z ∈ w280036, ‖u - w305471 u‖ ≤ ‖u - z‖)
    (hU : ∀ u ∈ U, u ∈ ball w065344 (v384309 μ κ * ρ / 2) ∧ w305471 u = ζ ∧ h ≤ ‖u - ζ‖ ∧
      ‖u - ζ‖ < 2 * h ∧ ‖u - ζ‖ < v384309 μ κ * ρ / 2) :
    w310941 c r η U (100 / sig μ ^ 2 * r⁻¹ ^ 2) := by
  have w732630 := w815583 μ
  have hσ2 := w905467 μ
  set θ := v384309 μ κ with w606571
  have w133273 := w948246 ι J c c U ζ h (sig μ) r η hh w732630 hr hη.le ?_ ?_ ?_
  · refine w804660 c r η w133273 le_rfl ?_
    have w797740 : r * sig μ ≤ 1 := by nlinarith
    have w195425 : 0 < r * sig μ := mul_pos hr w732630
    have h1 : 8 / (r * sig μ) + 2 ≤ 10 / (r * sig μ) := by
      have : 2 ≤ 2 / (r * sig μ) := by
        rw [le_div_iff₀ w195425]
        linarith
      have e : 10 / (r * sig μ) = 8 / (r * sig μ) + 2 / (r * sig μ) := by ring
      linarith
    calc (8 / (r * sig μ) + 2) ^ 2 ≤ (10 / (r * sig μ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 100 / sig μ ^ 2 * r⁻¹ ^ 2 := by
          field_simp
          ring
  · intro u hu
    obtain ⟨-, w247376, -, h2, -⟩ := hU u hu
    rw [mem_ball, dist_eq_norm]
    exact h2
  · intro u0 hu0 a
    obtain ⟨hB, w247376, w767044, -, hd⟩ := hU u0 hu0
    have w845741 : sig μ * h ≤ h := by nlinarith
    have w123226 : ball u0 h ⊆ ball w065344 (θ * ρ) := by
      intro z hz
      rw [mem_ball] at hz hB ⊢
      have := dist_triangle z u0 w065344
      linarith
    have w604305 : ball w065344 (θ * ρ) ⊆ ball w065344 (3 * ρ) := ball_subset_ball (by nlinarith)
    have w553166 : u0 ∈ ball w065344 (θ * ρ) := ball_subset_ball (by nlinarith) hB
    have w174565 : ∀ α, P a α → ∀ z ∈ ball u0 h, c a z α ≠ 0 := by
      intro α hP z hz h0
      have w023101 := w822317 a α z hP (w123226 hz) h0
      have h1 := w862813 u0 z w023101
      rw [w247376] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_pi.2 fun α => ?_
      by_cases hP : P a α
      · exact (w187731 a α hP u0 w553166).2.1.mono (ball_subset_ball (by nlinarith))
      · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
        exact w579418 a α hP z (w604305 (w123226 (ball_subset_ball w845741 hz)))
    · obtain ⟨α, hP⟩ := w030438 a
      exact fun h0 => w174565 α hP u0 (mem_ball_self hh) (congrFun h0 α)
    · intro z hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      by_cases hP : P a α
      · refine (w701404 μ κ ρ (fun z => c a z α) u0 h hρ (w187731 a α hP u0 w553166) hh
          (by nlinarith) (w174565 α hP) z hz).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c a u0) α) (by norm_num)
      · rw [w579418 a α hP z (w604305 (w123226 (ball_subset_ball w845741 hz))), norm_zero]
        positivity
  · intro u _ u0 _ a
    exact ⟨1, by simpa using mul_nonneg hη.le (norm_nonneg (c a u0))⟩

end w099071.A.w112753
