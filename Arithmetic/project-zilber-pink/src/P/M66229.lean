module

public import P.M48730
import P.M83340

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w700974

abbrev w682037 (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

theorem w839528 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  have key := (isLittleO_log_rpow_rpow_atTop k hs).bound one_pos
  filter_upwards [key, eventually_ge_atTop 0] with J w513829 w632629
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg w632629 s)] at w513829
  exact (le_abs_self _).trans w513829

theorem w790793 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero

theorem w402079 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

theorem w442390 : Tendsto v066965 atTop (𝓝 0) := by
  have h2 := w402079.pow 2
  rw [zero_pow two_ne_zero] at h2
  exact h2

variable {b : ℕ} {J : ℝ}

theorem w907137 (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem w894491 : Real.log J ^ b ≤ w682037 b J := Nat.le_ceil (Real.log J ^ b)

theorem w606152 (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ w682037 b J :=
  le_trans (one_le_pow₀ (by linarith)) w894491

theorem w133139 (h : 3 ≤ Real.log J) : w682037 b J ≤ Real.log J ^ (b + 1) := by
  have h1 : (1 : ℝ) ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have h2 : (w682037 b J : ℝ) < Real.log J ^ b + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : Real.log J ^ b + 1 ≤ Real.log J ^ b * Real.log J := by nlinarith
  rw [pow_succ]
  linarith

theorem w897219 (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * v066965 J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (w682037 b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have hpos : ∀ᶠ J in atTop, 0 < Real.log J ^ b := (w907137 hb).eventually_gt_atTop 0
  have hL : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h3 : Tendsto (fun J => 3 * v066965 J) atTop (𝓝 0) := by simpa using w442390.const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [h, hpos] with J w513829 w632629
    have hm : 0 < (Real.log J ^ b) ^ m := pow_pos w632629 m
    rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm _ κ]
    exact w513829
  have hr : Tendsto (fun J => ((w682037 b J : ℝ) / Real.log J ^ b) ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_nat_ceil_div_atTop.comp (w907137 hb)).pow m
  have hq := hL.div hr one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hpos] with J w632629
  simp only [Pi.div_apply]
  rw [div_pow, div_div_div_cancel_right₀ (pow_pos w632629 m).ne']

end w357961.w075803.w700974
