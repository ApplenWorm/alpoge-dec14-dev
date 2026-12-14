module
public import P.M60024

@[expose] public section

open Filter Topology

namespace w357961.w075803.w894415
open w913560
variable {R : w913560}

theorem w602301 {f : ℕ → ℝ} {t : ℝ} (h : ∀ i, f i = t * R.J i) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [w508728.eventually_gt_atTop 0] with i w513829
  rw [h, mul_div_cancel_right₀ _ w513829.ne']

theorem w963536 {f g : ℕ → ℝ} {t C : ℝ} (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (h : ∀ᶠ i in (R.U : Filter ℕ), |f i - g i| ≤ C) : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  have h0 : Tendsto (fun i => (f i - g i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop w508728)
    filter_upwards [h, w508728.eventually_gt_atTop 0] with i hi w513829
    rw [Real.norm_eq_abs, abs_div, abs_of_pos w513829]
    exact div_le_div_of_nonneg_right hi w513829.le
  have hs := hg.add h0
  rw [add_zero] at hs
  exact hs.congr fun i => by ring

theorem w038148 {u : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 t)) : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds ht)] with i hi
  by_contra hlt
  rcases (show u i = 0 ∨ u i = 1 by omega) with h0 | h0 <;> simp [h0] at hi

theorem w973237 {u v : ℕ → ℕ} (w573381 : R.v860484 (w220534 v)) (h : ∀ i, u i ≤ v i) : R.v860484 (w220534 u) := by
  obtain ⟨C, hC⟩ := w573381
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa [w220534] using (Nat.cast_le (α := ℝ)).2 (h i)

end w357961.w075803.w894415
