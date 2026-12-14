module

public import P.M51409

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701
open scoped NNReal

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X]

namespace w602605

theorem w699133 {x ρ s : ℝ} (hρ : 1 ≤ ρ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → r * x ≤ r ^ 2 * ρ ^ 2 / 2 + s) :
    x ≤ 3 / 2 * ρ * √s := by
  have w401770 : 0 < ρ := by linarith
  rcases hs0.lt_or_eq with hs | hs
  · obtain ⟨t, ht⟩ : ∃ t, t = √s := ⟨_, rfl⟩
    rw [← ht]
    have w846707 : 0 < t := ht ▸ Real.sqrt_pos.mpr hs
    have w038255 : t ≤ 1 := ht ▸ Real.sqrt_le_one.mpr hs1
    have w654578 : t ^ 2 = s := ht ▸ Real.sq_sqrt hs0
    have hr0 : 0 < t / ρ := div_pos w846707 w401770
    have hr1 : t / ρ ≤ 1 := (div_le_one w401770).mpr (by linarith)
    have key := h (t / ρ) hr0 hr1
    have e1 : (t / ρ) ^ 2 * ρ ^ 2 = t ^ 2 := by field_simp
    have e2 : t / ρ * x = t * (x / ρ) := by ring
    have w475049 : t * (x / ρ) ≤ t * (3 / 2 * t) := by
      rw [← e2]
      nlinarith [key, e1, w654578]
    have h3 : x / ρ ≤ 3 / 2 * t := le_of_mul_le_mul_left w475049 w846707
    rw [div_le_iff₀ w401770] at h3
    linarith
  · subst hs
    rw [Real.sqrt_zero, mul_zero]
    by_contra hc
    push_neg at hc
    have w337119 : 0 < ρ ^ 2 := by positivity
    have hr0 : 0 < min 1 (x / ρ ^ 2) := lt_min one_pos (div_pos hc w337119)
    have hr1 : min 1 (x / ρ ^ 2) ≤ 1 := min_le_left _ _
    have hrx : min 1 (x / ρ ^ 2) ≤ x / ρ ^ 2 := min_le_right _ _
    have key := h _ hr0 hr1
    have w829370 : min 1 (x / ρ ^ 2) * ρ ^ 2 ≤ x := by rwa [le_div_iff₀ w337119] at hrx
    nlinarith [mul_le_mul_of_nonneg_left w829370 hr0.le, mul_pos hr0 hc]

end w602605

namespace w907395

variable (S : w907395 𝔏 X)

theorem w792086 {n : X} (hn : n ∈ S.w053045) {u z : w560912 𝔏} (hu : w106374 u) (hz : w106374 z)
    {r : ℝ≥0} (hr : r ≤ 1) :
    (r : ℝ) * S.w464261 n z (S.R n u) ≤
      (r : ℝ) ^ 2 * w225675 z ^ 2 / 2 + r * w530770 u z + S.w316019 n u z := by
  have w249481 : n ∈ S.Z := S.w270493 hn
  have w677183 : S.R n u ∈ S.Z := S.w107474 n hn u hu
  have w505982 : w106374 (r • z) := w721383 hz r
  have w903077 : S.R n (r • z) ∈ S.Z := S.w107474 n hn _ w505982
  have h0 : w106374 (0 : w560912 𝔏) := w560912.w745794
  have hcmp := S.cmp n hn (S.R n u) w677183 (r • z) w505982
  rw [S.w399060 n hn u hu, w889675, S.w110835 _ w677183 r z hz, S.w110835 _ w249481 r z hz] at hcmp
  have hlip := S.w200129 (S.R n u) w677183 (S.R n (r • z)) w903077 u 0 hu h0
  rw [S.w384365 _ w677183, S.w384365 _ w903077, sub_zero, sub_zero] at hlip
  have w760735 : S.b u (S.R n u) - S.b u (S.R n (r • z)) ≤ w225675 u * dist (S.R n u) (S.R n (r • z)) :=
    (le_abs_self _).trans hlip
  have hR := S.w263376 n hn u u hu hu
  rw [w206583] at hR
  have hmono := S.w055374 hn hu hz (s := r) (t := 1) hr
  rw [one_smul] at hmono
  have w799057 : S.w316019 n u (r • z) = S.b u (S.R n (r • z)) - S.b u n - r * w530770 u z := by
    unfold w316019 w464261
    rw [w659468]
  rw [w799057] at hmono
  have w579870 := dist_nonneg (x := S.R n u) (y := S.R n (r • z))
  have hu0 := w603083 u
  unfold w464261
  nlinarith [sq_nonneg (w225675 u - dist (S.R n u) (S.R n (r • z)))]

theorem w362299 {n : X} (hn : n ∈ S.w053045) {u z : w560912 𝔏} (hu : w106374 u) (hz : w106374 z)
    {κ e ρ : ℝ} (hκ : |w530770 u z| ≤ κ) (he : S.w464261 n u (S.R n z) ≤ e) (hzρ : w225675 z ≤ ρ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * S.w464261 n z (S.R n u) ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) ∧
      r * S.w316019 n z u ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) := by
  have w701365 : r.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr1
  have key := S.w792086 hn hu hz w701365
  rw [Real.coe_toNNReal _ hr0.le] at key
  have hz2 : w225675 z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (w603083 z) hzρ 2
  have w367731 : r ^ 2 * w225675 z ^ 2 ≤ r ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)
  have hδ : S.w316019 n u z = S.w464261 n u (S.R n z) - w530770 u z := rfl
  have w169478 := neg_abs_le (w530770 u z)
  have w336326 : 0 ≤ κ := (abs_nonneg _).trans hκ
  have hD : S.w316019 n z u = S.w464261 n z (S.R n u) - w530770 u z := by
    unfold w316019
    rw [w044525]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ κ + w530770 u z by linarith),
      mul_nonneg hr0.le w336326]
  · rw [hD]
    nlinarith

theorem w682406 {n : X} (hn : n ∈ S.w053045) {u z : w560912 𝔏} (hu : w106374 u) (hz : w106374 z)
    {κ e : ℝ} (hκ : |w530770 u z| ≤ κ) (he : S.w464261 n u (S.R n z) ≤ e) :
    0 ≤ S.w316019 n u z ∧ S.w316019 n u z ≤ e + κ := by
  have h0 := S.w992500 hn hu hz
  have h1 : S.w316019 n u z = S.w464261 n u (S.R n z) - w530770 u z := rfl
  have := neg_abs_le (w530770 u z)
  exact ⟨h0, by linarith⟩

theorem w104914 {n : X} (hn : n ∈ S.w053045) {u z : w560912 𝔏} (hu : w106374 u) (hz : w106374 z)
    {κ e ρ : ℝ} (hκ : |w530770 u z| ≤ κ) (he : S.w464261 n u (S.R n z) ≤ e) (w789554 : e + κ ≤ 1)
    (hzρ : w225675 z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.w316019 n z u ≤ 3 / 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.w682406 hn hu hz hκ he
  exact w602605.w699133 hρ (h0.trans h1) w789554 fun r hr0 hr1 =>
    (S.w362299 hn hu hz hκ he hzρ hr0 hr1).2

theorem w076100 {n : X} (hn : n ∈ S.w053045) {u z : w560912 𝔏} (hu : w106374 u) (hz : w106374 z)
    {κ e ρ : ℝ} (hκ : |w530770 u z| ≤ κ) (he : S.w464261 n u (S.R n z) ≤ e) (w789554 : e + κ ≤ 1)
    (hzρ : w225675 z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.w464261 n z (S.R n u) ≤ 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.w682406 hn hu hz hκ he
  have h := w602605.w699133 hρ (h0.trans h1) w789554 fun r hr0 hr1 =>
    (S.w362299 hn hu hz hκ he hzρ hr0 hr1).1
  have : 0 ≤ ρ * √(e + κ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem w142540 {n : X} (hn : n ∈ S.w053045) {u z : w560912 𝔏} (hu : w106374 u) (hz : w106374 z)
    (w108786 : w636320 u) (hzb : w636320 z)
    {κ e ρ : ℝ} (hκ : |w530770 u z| ≤ κ) (he : S.w464261 n u (S.R n z) ≤ e) (w789554 : e + κ ≤ 1)
    (hzρ : w225675 z ≤ ρ) (hρ : 1 ≤ ρ) :
    dist (S.R (S.R n z) u) (S.R (S.R n u) z) ≤ 5 * √ρ * (e + κ) ^ (1 / 4 : ℝ) := by
  obtain ⟨w522544, hδ⟩ := S.w682406 hn hu hz hκ he
  have hs0 : 0 ≤ e + κ := w522544.trans hδ
  have hA := S.w896518 hn hu hz hzb
  have hB := S.w896518 hn hz hu w108786
  rw [w661912 z u] at hB
  have hD := S.w104914 hn hu hz hκ he w789554 hzρ hρ
  obtain ⟨q, hq⟩ : ∃ q, q = (e + κ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hq]
  have w190203 : 0 ≤ q := hq ▸ Real.rpow_nonneg hs0 _
  have w423175 : q ^ 2 = √(e + κ) := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have w401770 : 0 ≤ ρ := by linarith
  have w054901 : √ρ ^ 2 = ρ := Real.sq_sqrt w401770
  have w906442 : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have w896916 : √(e + κ) ≤ 1 := Real.sqrt_le_one.mpr w789554
  have w494859 : 0 ≤ √(e + κ) := Real.sqrt_nonneg _
  have hss : e + κ ≤ √(e + κ) := by
    have := Real.sq_sqrt hs0
    nlinarith
  have w404670 : 0 ≤ 2 * √ρ * q := by positivity
  have w944431 : (2 * √ρ * q) ^ 2 = 4 * ρ * √(e + κ) := by
    rw [show (2 * √ρ * q) ^ 2 = 4 * √ρ ^ 2 * q ^ 2 by ring, w054901, w423175]
  have w691115 : 0 ≤ ρ * √(e + κ) := mul_nonneg w401770 w494859
  have hA' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n z) u) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg w404670 two_ne_zero).mp ?_
    rw [w944431]
    nlinarith
  have hB' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg w404670 two_ne_zero).mp ?_
    rw [w944431]
    nlinarith
  calc dist (S.R (S.R n z) u) (S.R (S.R n u) z)
      ≤ dist (S.R (S.R n z) u) (S.R n (u ⊞₂ z)) + dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) :=
        dist_triangle _ _ _
    _ ≤ 2 * √ρ * q + 2 * √ρ * q := add_le_add (by rw [dist_comm]; exact hA') hB'
    _ ≤ 5 * √ρ * q := by nlinarith [mul_nonneg w906442 w190203]

end w907395

end w920300.w196431

