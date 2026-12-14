module
public import P.M45997

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
namespace v232698
variable {R : w913560} (S : v232698 R)

theorem w233214 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.w838450).mono_left R.hU

theorem w506348 : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ (S.lam i : ℝ) ∧ 1 ≤ R.J i ∧ (S.lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ) := by
  filter_upwards [S.w233214.eventually_ge_atTop 1, R.hU (R.w513829.eventually_ge_atTop 1),
    R.hU S.w084376] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem w627796 : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [S.w506348] with i ⟨hl, w513829, _⟩
  exact mul_pos (pow_pos (by linarith) 2) (by linarith)

theorem _root_.w357961.w075803.w913560.w953660 (R : w913560) (K : ℝ) {s t ε : ℝ} (h : s < t) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * R.J i ^ t := by
  have hT := R.hU (((tendsto_rpow_atTop (sub_pos.2 h)).comp R.w513829).eventually_ge_atTop (|K| / ε))
  filter_upwards [R.hU (R.w513829.eventually_gt_atTop 0), hT] with i hi hk
  have hk' : |K| ≤ ε * R.J i ^ (t - s) := (div_le_iff₀' hε).1 hk
  have hs : 0 ≤ R.J i ^ s := Real.rpow_nonneg hi.le s
  calc K * R.J i ^ s ≤ (ε * R.J i ^ (t - s)) * R.J i ^ s :=
        mul_le_mul_of_nonneg_right ((le_abs_self K).trans hk') hs
    _ = ε * R.J i ^ t := by rw [mul_assoc, ← Real.rpow_add hi, sub_add_cancel]

theorem w454258 (K : ℝ) {s ε : ℝ} (h : s < 1) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [R.w953660 K h hε, S.w506348] with i hi ⟨hl, w513829, _⟩
  rw [Real.rpow_one] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hl)

theorem w321100 {C B a ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R.J i ^ (1 / 2 : ℝ) →
      C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  have w646646 : 0 < 2 + B * a := by positivity
  filter_upwards [S.w506348, S.w454258 (C * Real.log (2 + B * a)) (s := 1 / 2) (by norm_num)
    (half_pos hε), S.w454258 (12 * C) (s := 3 / 4) (by norm_num) (half_pos hε)]
    with i ⟨hl, w513829, w308795⟩ h1 h2 ρ w401770 hρ
  have w632629 : 0 < R.J i := by linarith
  have hle : ∀ x : ℝ, x ≤ 1 → R.J i ^ x ≤ R.J i := fun x hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le w513829 hx
  have w536689 := w308795.trans (hle _ (by norm_num))
  have w298106 := hρ.trans (hle _ (by norm_num))
  have hx0 : 0 ≤ ρ * B * (a * (S.lam i * R.J i)) := by positivity
  have hx : 2 + ρ * B * (a * (S.lam i * R.J i)) ≤ (2 + B * a) * R.J i ^ 3 := by
    have : ρ * (S.lam i * R.J i) ≤ R.J i ^ 3 := by
      calc ρ * (S.lam i * R.J i) ≤ R.J i * (R.J i * R.J i) := by gcongr
        _ = R.J i ^ 3 := by ring
    have h3 : 1 ≤ R.J i ^ 3 := one_le_pow₀ w513829
    nlinarith [mul_nonneg hB ha]
  have hL : Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤
      Real.log (2 + B * a) + 12 * R.J i ^ (1 / 4 : ℝ) := by
    have w463900 : Real.log (R.J i) ≤ R.J i ^ (1 / 4 : ℝ) / (1 / 4) :=
      Real.log_le_rpow_div w632629.le (by norm_num)
    calc _ ≤ Real.log ((2 + B * a) * R.J i ^ 3) := Real.log_le_log (by linarith) hx
      _ = Real.log (2 + B * a) + 3 * Real.log (R.J i) := by
        rw [Real.log_mul w646646.ne' (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ _ := by linarith
  have hsplit : R.J i ^ (1 / 2 : ℝ) * R.J i ^ (1 / 4 : ℝ) = R.J i ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add w632629]
    norm_num
  calc C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i)))
      ≤ C * R.J i ^ (1 / 2 : ℝ) * (Real.log (2 + B * a) + 12 * R.J i ^ (1 / 4 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hρ hC) hL (Real.log_nonneg (by linarith))
          (by positivity)
    _ = C * Real.log (2 + B * a) * R.J i ^ (1 / 2 : ℝ) + 12 * C * R.J i ^ (3 / 4 : ℝ) := by
        rw [← hsplit]; ring
    _ ≤ ε / 2 * ((S.lam i : ℝ) ^ 2 * R.J i) + ε / 2 * ((S.lam i : ℝ) ^ 2 * R.J i) :=
        add_le_add h1 h2
    _ = ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by ring

theorem w633177 {C e ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, 0 ≤ r → r ≤ e * S.lam i →
      C * r ^ 3 * Real.log (2 * r) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.w506348, R.w953660 (2 * C * e ^ 4) (s := 1 / 10) (t := 1) (by norm_num) hε]
    with i ⟨hl, w513829, w308795⟩ hK r hr0 hr
  rw [Real.rpow_one] at hK
  have w667311 : (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  calc C * r ^ 3 * Real.log (2 * r) ≤ C * r ^ 3 * (2 * r) :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ = 2 * C * r ^ 4 := by ring
    _ ≤ 2 * C * (e * S.lam i) ^ 4 := by gcongr
    _ = (S.lam i : ℝ) ^ 2 * (2 * C * e ^ 4 * (S.lam i : ℝ) ^ 2) := by ring
    _ ≤ (S.lam i : ℝ) ^ 2 * (ε * R.J i) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left w667311 (by positivity)).trans hK) (by positivity)
    _ = ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by ring

theorem w605332 (a : ℝ≥0) :
    Tendsto (fun i => ((max 1 ⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 a) := by
  have w974735 : Tendsto (fun i => (a : ℝ) + (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 a) := by
    simpa using S.w233214.inv_tendsto_atTop.const_add (a : ℝ)
  have hpos := S.w233214.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w974735 ?_ ?_ <;>
    filter_upwards [hpos] with i hi <;> push_cast
  · rw [le_div_iff₀ hi]
    exact le_max_of_le_right (Nat.le_ceil _)
  · rw [div_le_iff₀ hi, add_mul, inv_mul_cancel₀ hi.ne']
    exact max_le (by nlinarith [a.2]) (Nat.ceil_lt_add_one (by positivity)).le

theorem w877372 {f : ℕ → ℝ} {c c' : ℝ} (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 c))
    (hc : c < c') : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ c' * S.lam i := by
  filter_upwards [h.eventually (gt_mem_nhds hc), S.w233214.eventually_gt_atTop 0]
    with i h1 h2
  exact ((div_lt_iff₀ h2).1 h1).le

end v232698
end w357961.w075803
