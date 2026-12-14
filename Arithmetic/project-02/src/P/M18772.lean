import P.M00370
import P.M35663
import P.M48703

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace w439130.w705092.w303889
open w541206 w742786

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A} {D : ℂ[X]}

theorem w541190 {P D : ℂ[X]} (hD : D ≠ 0) (h : ¬D ∣ P) :
    ∃ β : ℂ, ∃ c > (0 : ℝ), ∀ᶠ T in 𝓝[≠] β, c ≤ ‖(T - β) * (P.eval T / D.eval T)‖ := by
  classical
  obtain ⟨P', D', hP, hD', hc⟩ := extract_gcd P D
  set g := gcd P D
  have w341762 : D' ≠ 0 := fun h₀ => hD (by rw [hD', h₀, mul_zero])
  have hu : ¬IsUnit D' := fun hu => h (by rw [hD', hP]; exact mul_dvd_mul_left _ hu.dvd)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root D' fun h₀ => hu (isUnit_iff_degree_eq_zero.2 h₀)
  obtain ⟨E, hE⟩ := dvd_iff_isRoot.2 hβ
  have w487440 : 0 < ‖P'.eval β‖ := norm_pos_iff.2 fun h₀ =>
    not_isUnit_X_sub_C β (isUnit_of_dvd_unit (dvd_gcd (dvd_iff_isRoot.2 h₀) ⟨E, hE⟩) hc)
  refine ⟨β, ‖P'.eval β‖ / 2 / (‖E.eval β‖ + 1), by positivity, ?_⟩
  have h₁ : ∀ᶠ T in 𝓝 β, ‖P'.eval β‖ / 2 < ‖P'.eval T‖ :=
    P'.continuous.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self w487440))
  have h₂ : ∀ᶠ T in 𝓝 β, ‖E.eval T‖ < ‖E.eval β‖ + 1 :=
    E.continuous.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have h₃ : ∀ᶠ T in cofinite, D.eval T ≠ 0 := D.eventually_eval_ne_zero_cofinite hD
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
    h₃.filter_mono (nhdsNE_le_cofinite β)] with T h₁ h₂ h₃
  rw [hP, hD', hE] at *
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_ne_zero_iff] at h₃ ⊢
  obtain ⟨h₄, h₅, h₆⟩ := h₃
  rw [show (T - β) * (g.eval T * P'.eval T / (g.eval T * ((T - β) * E.eval T))) = P'.eval T / E.eval T by field_simp,
    norm_div]
  exact div_le_div₀ (norm_nonneg _) h₁.le (norm_pos_iff.2 h₆) h₂.le

theorem w336470 (hb : v359387 φ b) (hk : 0 < k) (w000881 : ∀ᶠ T in cofinite, (w715738 φ T).ncard = k)
    (hD : D ≠ 0) (h : w075430 φ a D < ⊤) (y : A) :
    ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ w715738 φ T, x y * x a = D.eval T * Q.eval T := by
  obtain ⟨N, hN⟩ := hb.w227578 fun l => y * a * b l
  have w592256 : ∀ T, (w715738 φ T).ncard = k → ∑ᶠ x ∈ w715738 φ T, x y * x a = N.trace.eval T := fun T hT => by
    simpa only [map_mul] using w028251 hk hT (hb.w188318 hk hT) hN
  by_cases hd : D ∣ N.trace
  · obtain ⟨Q, hQ⟩ := hd
    exact ⟨Q, w000881.mono fun T hT => by rw [w592256 T hT, hQ, eval_mul]⟩
  obtain ⟨β, c, hc, hβ⟩ := w541190 hD hd
  obtain ⟨C, n, hC, hy⟩ := hb.w127987 y
  set M := C * (1 + ‖β‖ ^ 2) ^ n + 1
  have hM : 0 < M := by positivity
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h₁ : ∀ᶠ T in 𝓝 β, C * (1 + ‖T‖ ^ 2) ^ n < M :=
    (by fun_prop : Continuous fun T : ℂ => C * (1 + ‖T‖ ^ 2) ^ n).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine absurd (w587552 (β := β) (c := c / (k * M)) (by positivity) ?_) h.ne
  filter_upwards [hβ, h₁.filter_mono nhdsWithin_le_nhds, w000881.filter_mono (nhdsNE_le_cofinite β)] with T h₂ h₃ hT
  obtain ⟨w, hw, hr⟩ := w311384 hk hT
  have hmem : ∀ i, w i ∈ w715738 φ T := fun i => hr ▸ mem_range_self i
  rw [← w592256 T hT, ← hr, finsum_mem_range hw, finsum_eq_sum_of_fintype, Finset.sum_div, Finset.mul_sum] at h₂
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (f := fun _ : Fin k => c / k)
    (g := fun i => M * ‖(T - β) * (w i a / D.eval T)‖) (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk'.ne']
      refine h₂.trans (norm_sum_le_of_le _ fun i _ => ?_)
      rw [mul_div_assoc, mul_left_comm, norm_mul]
      refine mul_le_mul_of_nonneg_right ((hy _).trans ?_) (norm_nonneg _)
      rw [show w i φ = T from hmem i]
      exact h₃.le)
  exact ⟨w i, hmem i, by rwa [← div_div, div_le_iff₀' hM]⟩

end w439130.w705092.w303889
