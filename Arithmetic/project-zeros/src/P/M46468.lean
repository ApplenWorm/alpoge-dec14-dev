module

public import Mathlib

@[expose] public section

noncomputable section

namespace w920300.v307400.w906566

def w059037 (k σ hi M T ϖ s : ℝ) : ℝ := k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T

structure Std (k σ lo hi M Θ T ϖ s Φ K : ℝ) : Prop where
  w305170 : 1 ≤ k
  w131946 : 1 ≤ σ
  w680893 : σ ≤ s
  w392930 : 1 ≤ M
  w776609 : 2 ≤ Θ
  w487912 : 100 ≤ T
  w443738 : Θ ^ 2 ≤ Φ
  w970058 : 0 < lo
  w761320 : lo ≤ hi
  w518708 : 4 * hi ≤ k * σ
  w230822 : 0 ≤ ϖ
  w178812 : 100 ≤ K

variable {k σ lo hi M Θ T ϖ s Φ K : ℝ}

theorem Std.w982453 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 ≤ k * hi * σ * ϖ ∧ 0 ≤ hi ^ 2 ∧ 0 ≤ M * k ^ 2 * s ∧ 0 ≤ k ^ 2 * σ ^ 2 / T := by
  have hk : 0 ≤ k := by linarith [h.w305170]
  have hσ : 0 ≤ σ := by linarith [h.w131946]
  have hhi : 0 ≤ hi := by linarith [h.w970058, h.w761320]
  have hM : 0 ≤ M := by linarith [h.w392930]
  have hs : 0 ≤ s := by linarith [h.w131946, h.w680893]
  have hT : 0 ≤ T := by linarith [h.w487912]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hk hhi) hσ) h.w230822, sq_nonneg hi,
    mul_nonneg (mul_nonneg hM (sq_nonneg k)) hs, div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg σ)) hT⟩

theorem w032291 (h : Std k σ lo hi M Θ T ϖ s Φ K) : 0 ≤ w059037 k σ hi M T ϖ s := by
  obtain ⟨t1, t2, w823203, w748634⟩ := h.w982453
  unfold w059037
  linarith

theorem Std.w909426 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * hi * σ * ϖ ≤ w059037 k σ hi M T ϖ s ∧ hi ^ 2 ≤ w059037 k σ hi M T ϖ s ∧ M * k ^ 2 * s ≤ w059037 k σ hi M T ϖ s ∧
      k ^ 2 * σ ^ 2 / T ≤ w059037 k σ hi M T ϖ s := by
  obtain ⟨t1, t2, w823203, w748634⟩ := h.w982453
  unfold w059037
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Std.v075138 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 < k ∧ 0 < σ ∧ 0 < hi ∧ 1 ≤ M ∧ 0 < T⁻¹ ∧ T⁻¹ ≤ 1 ∧ 4 ≤ Φ ∧ Θ ≤ Φ ∧ 4 ≤ Φ * M ∧ 1 ≤ s ∧
      hi ≤ k * σ ∧ 1 ≤ M * k ^ 2 * s ∧ 0 ≤ Φ * M * w059037 k σ hi M T ϖ s := by
  have hk := h.w305170
  have hσ := h.w131946
  have hM := h.w392930
  have hΘ := h.w776609
  have w193130 := h.w443738
  have hhi : 0 < hi := lt_of_lt_of_le h.w970058 h.w761320
  have hs : 1 ≤ s := le_trans hσ h.w680893
  have w053627 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hT : 1 ≤ T := by linarith [h.w487912]
  have w220764 : 4 ≤ Φ := by nlinarith
  have w284278 : 4 ≤ Φ * M := by nlinarith
  refine ⟨by linarith, by linarith, hhi, hM, inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hT, w220764,
    by nlinarith, w284278, hs, by linarith [h.w518708], ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM w053627) hs
  · exact mul_nonneg (by linarith) (w032291 h)

theorem Std.w373079 (h : Std k σ lo hi M Θ T ϖ s Φ K) {x : ℝ} (hx : x ≤ w059037 k σ hi M T ϖ s) :
    x ≤ Φ * M * w059037 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, w284278, -, -, -, -⟩ := h.v075138
  exact hx.trans (le_mul_of_one_le_left (w032291 h) (by linarith))

theorem Std.w771539 (h : Std k σ lo hi M Θ T ϖ s Φ K) {c : ℝ} (hc : c ≤ K) :
    c * (Φ * M * w059037 k σ hi M T ϖ s) ≤ K * Φ * M * w059037 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w982678⟩ := h.v075138
  have := mul_le_mul_of_nonneg_right hc w982678
  linarith

theorem Std.w942674 (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ : ℝ} (hθ : θ ≤ Φ) :
    θ * (M * k ^ 2 * σ) ≤ Φ * M * (M * k ^ 2 * s) := by
  obtain ⟨hk, hσ, -, hM, -, -, w220764, w193130, -, -, -, -, -⟩ := h.v075138
  have h1 : M * k ^ 2 * σ ≤ M * k ^ 2 * s :=
    mul_le_mul_of_nonneg_left h.w680893 (mul_nonneg (by linarith) (sq_nonneg k))
  have h2 : M * k ^ 2 * s ≤ M * (M * k ^ 2 * s) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (by linarith [h.w680893])) hM
  have h3 : 0 ≤ M * k ^ 2 * σ := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) hσ.le
  have := mul_le_mul hθ (h1.trans h2) h3 (by linarith)
  linarith

theorem Std.w582334 (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ x : ℝ} (hθ : θ ≤ Φ) (hx0 : 0 ≤ x)
    (hx : x ≤ w059037 k σ hi M T ϖ s) : θ * M * x ≤ Φ * M * w059037 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, w220764, -, -, -, -, -, -⟩ := h.v075138
  exact mul_le_mul (mul_le_mul_of_nonneg_right hθ (by linarith)) hx hx0 (by nlinarith)

theorem Std.w945969 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * (k * σ) * (σ / T ^ 2) ≤ k ^ 2 * σ ^ 2 / T ∧ 0 ≤ k * (k * σ) * (σ / T ^ 2) := by
  obtain ⟨hk, hσ, -, -, w846707, w038255, -, -, -, -, -, -, -⟩ := h.v075138
  obtain ⟨-, -, -, w748634⟩ := h.w982453
  have w404670 : 0 < T := by linarith [h.w487912]
  have e : k * (k * σ) * (σ / T ^ 2) = k ^ 2 * σ ^ 2 / T * T⁻¹ := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    calc k ^ 2 * σ ^ 2 / T * T⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 := mul_le_mul_of_nonneg_left w038255 w748634
      _ = _ := mul_one _
  · rw [e]
    exact mul_nonneg w748634 w846707.le

theorem w856919 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S w912468 nz : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ) (w169886 : 0 ≤ w912468)
    (w929843 : w912468 ^ 2 ≤ S + T⁻¹) (w924035 : 0 ≤ nz) (hnz : nz ≤ σ * w912468 + (2 + σ / T ^ 2)) :
    k ^ 2 * nz ^ 2 ≤ k ^ 2 * (σ ^ 2 * S) + K * Φ * M * w059037 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, -, hM, w846707, w038255, w220764, w193130, w284278, hs1, -, w880021, w982678⟩ := h.v075138
  obtain ⟨-, -, w462446, w810668⟩ := h.w909426
  obtain ⟨-, -, w823203, w748634⟩ := h.w982453
  have w857782 : 1 ≤ T := by linarith [h.w487912]
  have w404670 : 0 < T := by linarith
  have hΘ := h.w776609
  have w812362 : 2 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have w859935 : σ / T ^ 2 ≤ σ := div_le_self hσ.le (one_le_pow₀ w857782)
  have w313471 : w912468 ≤ M * Θ := by nlinarith [sq_nonneg (w912468 - 1)]
  have w053627 : 0 ≤ k ^ 2 := sq_nonneg k
  have w617143 : nz ^ 2 ≤ (σ * w912468 + (2 + σ / T ^ 2)) ^ 2 := pow_le_pow_left₀ w924035 hnz 2
  have w020316 := mul_le_mul_of_nonneg_left w617143 w053627
  have w209388 : k ^ 2 * σ ^ 2 * w912468 ^ 2 ≤ k ^ 2 * σ ^ 2 * (S + T⁻¹) :=
    mul_le_mul_of_nonneg_left w929843 (mul_nonneg w053627 (sq_nonneg σ))
  have w548106 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ w059037 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact w810668
  have f1 : k ^ 2 * σ * w912468 ≤ k ^ 2 * σ * (M * Θ) := mul_le_mul_of_nonneg_left w313471 (mul_nonneg w053627 hσ.le)
  have w611070 := h.w942674 w193130
  have w812554 : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * w059037 k σ hi M T ϖ s := mul_le_mul_of_nonneg_left w462446 (by nlinarith)
  have f2 : k ^ 2 * σ * w912468 * (σ / T ^ 2) ≤ k ^ 2 * σ * (M * Θ) * (σ / T ^ 2) := mul_le_mul_of_nonneg_right f1 hu0
  obtain ⟨x1, x0⟩ := h.w945969
  have w189500 := h.w582334 w193130 x0 (x1.trans w810668)
  have w207706 : k ^ 2 ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 ≤ M * k ^ 2 := le_mul_of_one_le_left w053627 hM
    have a2 : M * k ^ 2 ≤ M * k ^ 2 * s := le_mul_of_one_le_right (by nlinarith) hs1
    linarith
  have w816711 : k ^ 2 * (σ / T ^ 2) ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 * (σ / T ^ 2) ≤ k ^ 2 * σ := mul_le_mul_of_nonneg_left w859935 w053627
    have a2 : k ^ 2 * σ ≤ k ^ 2 * s := mul_le_mul_of_nonneg_left h.w680893 w053627
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (by nlinarith) hM
    linarith
  have w337210 : k ^ 2 * (σ / T ^ 2) ^ 2 ≤ k ^ 2 * σ ^ 2 / T := by
    have e : k ^ 2 * (σ / T ^ 2) ^ 2 = k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ := by field_simp <;> ring
    rw [e]
    calc k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ w857782)) w748634
      _ = _ := mul_one _
  have w731638 := h.w373079 (w207706.trans w462446)
  have w969539 := h.w373079 (w816711.trans w462446)
  have w120277 := h.w373079 (w337210.trans w810668)
  have w393090 := h.w373079 w548106
  have w763547 := h.w771539 (c := 16) (by linarith [h.w178812])
  have ex : k ^ 2 * (σ * w912468 + (2 + σ / T ^ 2)) ^ 2 = k ^ 2 * σ ^ 2 * w912468 ^ 2 + 4 * (k ^ 2 * σ * w912468) +
      2 * (k ^ 2 * σ * w912468 * (σ / T ^ 2)) + 4 * k ^ 2 + 4 * (k ^ 2 * (σ / T ^ 2)) + k ^ 2 * (σ / T ^ 2) ^ 2 := by ring
  rw [ex] at w020316
  linarith

theorem w303533 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg F w694046 : ℝ} (w380669 : 0 ≤ w694046) (w082353 : w694046 ≤ Φ)
    (hF : F ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + w694046 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    F ≤ k ^ 2 * (σ ^ 2 * S) - 2 * k * (σ * Dg) + K * Φ * M * w059037 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, w220764, -, -, -, -, -, -⟩ := h.v075138
  obtain ⟨t1, t2, w823203, w748634⟩ := h.w982453
  have w660186 : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ w059037 k σ hi M T ϖ s := by unfold w059037; linarith
  have h2 := h.w582334 w082353 (by linarith) w660186
  have h3 := h.w771539 (c := 1) (by linarith [h.w178812])
  linarith

theorem w473436 (h : Std k σ lo hi M Θ T ϖ s Φ K) (w766565 : ℝ) (w562137 : 0 ≤ w766565) (hK : 16 * w766565 + 3 ≤ K)
    {S w912468 w086941 w924442 w464261 : ℝ} (w929843 : w912468 ^ 2 ≤ S + T⁻¹) (w581550 : 2 * (k * σ) * w924442 - (k * σ) ^ 2 * w912468 ^ 2 ≤ w086941 ^ 2)
    (hip : k * σ * S + w464261 - (w766565 * Θ ^ 2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * √M) + k * σ * T⁻¹) ≤ w924442) :
    k ^ 2 * (σ ^ 2 * S) + 2 * k * σ * w464261 - K * Φ * M * w059037 k σ hi M T ϖ s ≤ w086941 ^ 2 := by
  obtain ⟨hk, hσ, hhi, hM, w846707, w038255, w220764, w193130, w284278, hs1, w253264, w880021, w982678⟩ := h.v075138
  obtain ⟨w747348, -, w462446, w810668⟩ := h.w909426
  obtain ⟨t1, -, w823203, w748634⟩ := h.w982453
  have w578897 := h.w305170
  have w293437 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have w155282 : Θ ^ 2 ≤ Φ := h.w443738
  have w552747 : 0 ≤ Φ * M := by linarith
  obtain ⟨x1, x0⟩ := h.w945969
  have w752010 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  obtain ⟨u, hu⟩ : ∃ u, u = σ / T ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hip x0 x1 w752010
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k + 1) * (2 + u) * √M := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = w766565 * Θ ^ 2 * (M * (hi * ϖ + k) + Q) + k * σ * T⁻¹ := ⟨_, rfl⟩
  rw [← hQ, ← hE] at hip
  have hc0 : 0 ≤ 2 + u := by linarith
  have hsq : √M ≤ M := by nlinarith [Real.sq_sqrt (show 0 ≤ M by linarith), Real.sqrt_nonneg M]
  have w087246 : Q ≤ 2 * k * (2 + u) * M := by
    rw [hQ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc0) hsq (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) hc0)
  have w524755 : 0 ≤ w766565 * Θ ^ 2 := mul_nonneg w562137 (sq_nonneg Θ)
  have w105579 : 2 * (k * σ) * (w766565 * Θ ^ 2 * Q) ≤ 2 * (k * σ) * (w766565 * Θ ^ 2 * (2 * k * (2 + u) * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w087246 w524755) (by linarith)
  have w350296 : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ = 2 * w766565 * (Θ ^ 2 * M * (k * hi * σ * ϖ)) +
      2 * w766565 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 2 * (k * σ) * (w766565 * Θ ^ 2 * Q) + 3 * (k ^ 2 * σ ^ 2 * T⁻¹) := by
    rw [hE]; ring
  have w746773 : 2 * (k * σ) * (w766565 * Θ ^ 2 * (2 * k * (2 + u) * M)) =
      8 * w766565 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 4 * w766565 * (Θ ^ 2 * M * (k * (k * σ) * u)) := by ring
  have w548106 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ w059037 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact w810668
  have a1 := mul_le_mul_of_nonneg_left (h.w582334 w155282 t1 w747348) w562137
  have a2 := mul_le_mul_of_nonneg_left
    ((h.w942674 w155282).trans (mul_le_mul_of_nonneg_left w462446 w552747)) w562137
  have a3 := mul_le_mul_of_nonneg_left (h.w582334 w155282 x0 (x1.trans w810668)) w562137
  have w531508 := h.w373079 w548106
  have w763547 := h.w771539 (c := 16 * w766565 + 3) hK
  have key : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ ≤ K * Φ * M * w059037 k σ hi M T ϖ s := by
    rw [w350296]
    have := w105579.trans_eq w746773
    linarith
  have l1 := mul_le_mul_of_nonneg_left hip (by linarith : 0 ≤ 2 * (k * σ))
  have w079641 : (k * σ) ^ 2 * w912468 ^ 2 ≤ (k * σ) ^ 2 * (S + T⁻¹) := mul_le_mul_of_nonneg_left w929843 (sq_nonneg _)
  linarith

theorem w415409 (h : Std k σ lo hi M Θ T ϖ s Φ K) {ms mU w250711 w438888 w701963 : ℝ} (hm : ms = mU + w250711) (hm0 : 0 ≤ ms)
    (w143865 : 0 ≤ w438888) (hn : w438888 ^ 2 ≤ M * Θ) (hsum : k * (-(σ * (ms + T⁻¹)) - (2 + σ / T ^ 2) * w438888) ≤ w701963) :
    -(k * hi * (σ * w250711 + σ * mU)) - K * Φ * M * w059037 k σ hi M T ϖ s ≤ hi * w701963 := by
  obtain ⟨hk, hσ, hhi, hM, w846707, w038255, w220764, w193130, w284278, hs1, w253264, w880021, w982678⟩ := h.v075138
  obtain ⟨-, -, w462446, w810668⟩ := h.w909426
  have hΘ := h.w776609
  have w812362 : 1 ≤ M * Θ := by nlinarith
  have hnle : w438888 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have e0 := mul_le_mul_of_nonneg_left hsum hhi.le
  have w548106 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ w059037 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact w810668
  have a1 : k * σ * T⁻¹ * hi ≤ k * σ * T⁻¹ * (k * σ) :=
    mul_le_mul_of_nonneg_left w253264 (mul_nonneg (mul_nonneg hk.le hσ.le) w846707.le)
  have w317265 := h.w373079 w548106
  have w713921 : k * hi ≤ k * (k * σ) := mul_le_mul_of_nonneg_left w253264 hk.le
  have a2 : k * hi * w438888 ≤ k * (k * σ) * (M * Θ) :=
    mul_le_mul w713921 hnle w143865 (mul_nonneg hk.le (mul_nonneg hk.le hσ.le))
  have a2' := (h.w942674 w193130).trans (mul_le_mul_of_nonneg_left w462446 (by nlinarith))
  have a3 : k * hi * (σ / T ^ 2) * w438888 ≤ k * (k * σ) * (σ / T ^ 2) * (M * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right w713921 hu0) hnle w143865
      (mul_nonneg (mul_nonneg hk.le (mul_nonneg hk.le hσ.le)) hu0)
  obtain ⟨x1, x0⟩ := h.w945969
  have w603827 := h.w582334 w193130 x0 (x1.trans w810668)
  have w763547 := h.w771539 (c := 4) (by linarith [h.w178812])
  subst hm
  linarith

theorem w096106 (h : Std k σ lo hi M Θ T ϖ s Φ K) {ny w824006 : ℝ} (w083915 : 0 ≤ ny) (hny : ny ≤ hi * w824006 + 2)
    (w587418 : 0 ≤ w824006) (w484146 : w824006 ^ 2 ≤ M * Θ) : ny ^ 2 ≤ K * Φ * M * w059037 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, w846707, w038255, w220764, w193130, w284278, hs1, w253264, w880021, w982678⟩ := h.v075138
  obtain ⟨-, w583709, w462446, -⟩ := h.w909426
  have e1 : ny ^ 2 ≤ (hi * w824006 + 2) ^ 2 := pow_le_pow_left₀ w083915 hny 2
  have e2 : (hi * w824006 + 2) ^ 2 ≤ 2 * (hi ^ 2 * w824006 ^ 2) + 8 := by nlinarith [sq_nonneg (hi * w824006 - 2)]
  have w694113 : hi ^ 2 * w824006 ^ 2 ≤ hi ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left w484146 (sq_nonneg hi)
  have w033666 := h.w582334 w193130 (sq_nonneg hi) w583709
  have w727708 : (8 : ℝ) ≤ 2 * (Φ * M * (M * k ^ 2 * s)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 w284278) (sub_nonneg.2 w880021)]
  have w586233 : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * w059037 k σ hi M T ϖ s := mul_le_mul_of_nonneg_left w462446 (by linarith)
  have w763547 := h.w771539 (c := 4) (by linarith [h.w178812])
  linarith

theorem w986281 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

theorem w637123 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg w086941 w694046 : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ)
    (w105040 : -(M * Θ * hi) ≤ Dg) (w380669 : 0 ≤ w694046) (w082353 : w694046 ≤ Φ) (w900305 : 0 ≤ w086941)
    (w581550 : w086941 ^ 2 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + w694046 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    2 * w086941 ≤ K * Φ * M * w059037 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, w846707, w038255, w220764, w193130, w284278, hs1, w253264, w880021, w982678⟩ := h.v075138
  obtain ⟨-, -, w462446, -⟩ := h.w909426
  obtain ⟨t1, t2, w823203, w748634⟩ := h.w982453
  have hΘ := h.w776609
  have w293437 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hB0 := w032291 h
  have hB1 : 1 ≤ w059037 k σ hi M T ϖ s := w880021.trans w462446
  have w660186 : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ w059037 k σ hi M T ϖ s := by unfold w059037; linarith
  have d3 := h.w582334 w082353 (by linarith) w660186
  have d1 : k ^ 2 * σ ^ 2 * S ≤ k ^ 2 * σ ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hS (by positivity)
  have d2 : 2 * k * σ * (-Dg) ≤ 2 * k * σ * (M * Θ * hi) :=
    mul_le_mul_of_nonneg_left (neg_le.mp w105040) (by linarith)
  have w531433 : 2 * k * σ * (M * Θ) * hi ≤ 2 * k * σ * (M * Θ) * (k * σ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [h.w518708]) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  have e1 : k * σ ≤ w059037 k σ hi M T ϖ s := by
    have a1 : k * σ ≤ k * s := mul_le_mul_of_nonneg_left h.w680893 hk.le
    have a2 := mul_le_mul_of_nonneg_right h.w305170 (mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ s))
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (mul_nonneg (sq_nonneg k) (by linarith)) hM
    linarith
  have w644158 : (k * σ) ^ 2 ≤ w059037 k σ hi M T ϖ s ^ 2 := pow_le_pow_left₀ w293437 e1 2
  have w501594 : (k * σ) ^ 2 * (M * Θ) ≤ w059037 k σ hi M T ϖ s ^ 2 * (Φ * M) :=
    mul_le_mul w644158 (by have := mul_le_mul_of_nonneg_left w193130 (by linarith : (0 : ℝ) ≤ M); linarith)
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have w675721 : 4 ≤ Φ * M * w059037 k σ hi M T ϖ s := by
    have := mul_le_mul w284278 hB1 (by norm_num) (by linarith); linarith
  have w624631 : 4 * (Φ * M * w059037 k σ hi M T ϖ s ^ 2) ≤ (Φ * M) * (Φ * M * w059037 k σ hi M T ϖ s ^ 2) :=
    mul_le_mul_of_nonneg_right w284278 (mul_nonneg (by linarith) (sq_nonneg _))
  have w458786 : 4 * (Φ * M * w059037 k σ hi M T ϖ s) ≤ (Φ * M * w059037 k σ hi M T ϖ s) * (Φ * M * w059037 k σ hi M T ϖ s) :=
    mul_le_mul_of_nonneg_right w675721 w982678
  have hK2 : (10000 : ℝ) ≤ K ^ 2 := by
    have := mul_le_mul h.w178812 h.w178812 (by norm_num) (by linarith [h.w178812]); linarith
  have w635076 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (Φ * M * w059037 k σ hi M T ϖ s))
  have hsq : (2 * w086941) ^ 2 ≤ (K * Φ * M * w059037 k σ hi M T ϖ s) ^ 2 := by linarith
  have hW : 0 ≤ K * Φ * M * w059037 k σ hi M T ϖ s := by
    have := h.w771539 (c := 0) (by linarith [h.w178812]); linarith
  exact w986281 hW hsq

end w920300.v307400.w906566
