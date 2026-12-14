module

public import P.M97598

@[expose] public section

open scoped NumberField

noncomputable section

namespace w920300.v493898.w279984

open w920300 w920300.v493898 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w481695 (w₀ : w178017 L) (ϖ : 𝓞 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (w183792 : β₀ ≤ 1 / 100) (C : ℝ)
    {ϑ δ : ℝ} (w370961 : 0 < ϑ) (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W w464435 K₀ : ℝ, 0 ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ((N * n * M * ((v153280 n + 1) * 2 ^ w334975 A x) : ℕ) : ℝ) ≤ 61 * K₀ →
    (2 : ℝ) ^ w334975 A x / (64 * n) * w031808 (Fintype.card (L ≃ₐ[ℚ] L)) n * W -
        Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (v153280 n + 1) * (4 * n) ≤ w464435 →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ lq w003666 : ℝ, x ^ 2 ≤ lq → lq ≤ 2 * x ^ 2 → x ^ 2 ≤ w003666 →
    w003666 ≤ lq + v888293 w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      w106401 (w334975 A x) (64 * n) (w226739 N n M)
          (w761646 (Fintype.card (L ≃ₐ[ℚ] L)) n (w226739 N n M)
            (h * W * w003666 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (w915061 w₀ ϖ) eL) (x ^ c₀) ≤
        h * w464435 * lq + K₀ * h * n ^ 2 *
          (1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + v888293 w₀ ϖ + |w915061 w₀ ϖ| + 1) * Real.log n +
            δ * Real.log x) := by
  classical
  have w110546 : (1 : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have w672386 : 0 ≤ v888293 w₀ ϖ := by
    unfold v888293
    have : 0 ≤ Real.log (max (w494630 w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hc0 : 0 < 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) := by positivity
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) w370961).bound hc0)
  refine ⟨max (max x₁ 3) (max (max (Real.exp (1 / ϑ))
    ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488))))
    (max ((4 * A + 28) / (δ / 488)) (5 * |w915061 w₀ ϖ| / (δ / 488)))), ?_⟩
  intro x hx n hn1 hxn w557339 N M hN hM hPa W w464435 K₀ w547309 w571209 hK w292249 h w420040 w926722 lq w003666 w395500 w603552
    w526778 w935724 ν w221587 w678936 eL w027846 w467043
  have hxa := le_trans (le_max_left _ _) hx
  have hxb := le_trans (le_max_right _ _) hx
  have w658010 : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hxa
  have hxc := le_trans (le_max_left _ _) hxb
  have hxd := le_trans (le_max_right _ _) hxb
  have hxe : Real.exp (1 / ϑ) ≤ x := le_trans (le_max_left _ _) hxc
  have w735895 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488)) ≤ x :=
    le_trans (le_max_right _ _) hxc
  have hxA : (4 * A + 28) / (δ / 488) ≤ x := le_trans (le_max_left _ _) hxd
  have w859508 : 5 * |w915061 w₀ ϖ| / (δ / 488) ≤ x := le_trans (le_max_right _ _) hxd
  rw [div_le_iff₀ (by positivity)] at w735895 hxA w859508
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have w922451 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have w353321 : 1 / ϑ ≤ Real.log x := by
    rw [← Real.log_exp (1 / ϑ)]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w143865 : (0 : ℝ) < n := by linarith
  have w555781 : 1 ≤ Real.log n := by
    have h1 : Real.log (x ^ ϑ) ≤ Real.log n := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxn
    rw [Real.log_rpow hx0] at h1
    have h2 : ϑ * (1 / ϑ) ≤ ϑ * Real.log x := mul_le_mul_of_nonneg_left w353321 w370961.le
    rw [mul_one_div_cancel w370961.ne'] at h2
    linarith
  have hlo : 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3 ≤ δ / 488 * n := by
    have h1 := hx₁ x w658010
    have w694113 : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), w694113] at h1
    have h2 : Real.log x ^ 3 ≤ 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n :=
      (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hxn hc0.le))
    calc 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3
        ≤ 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n) := by gcongr
      _ = δ / 488 * n := by field_simp
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hN hn1) hM : 1 * 1 * 1 ≤ N * n * M)
  have w572634 : ((N * n * M : ℕ) : ℝ) ≤ x ^ c₀ := by
    refine hPa.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    linarith [le_abs_self aQ]
  have hxS : x ≤ x ^ c₀ := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ])
  have w122025 : 1024 * x ^ 7 ≤ (2 : ℝ) ^ w334975 A x := by
    have h1 := w427694 hA hx1
    have h2 : x ^ (7 : ℝ) ≤ x ^ (2 * A + 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : x ^ (7 : ℝ) = x ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast x 7
    rw [h3] at h2; linarith
  have hg : (w334975 A x : ℝ) ≤ (4 * A + 25) * x := by
    have h1 := w984604 hA hx1
    have h2 : Real.logb 2 x ≤ 2 * x := by
      rw [Real.logb]
      have w667311 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have w246520 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
      rw [div_le_iff₀ (by linarith)]
      have h4 := mul_lt_mul_of_pos_left w667311 (by linarith : (0 : ℝ) < 2 * x)
      linarith only [h4, w246520]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * A + 7)
    linarith only [h1, h3, hx1]
  have hg0 : (0 : ℝ) ≤ (w334975 A x : ℝ) := Nat.cast_nonneg _
  have hnp : ((w031808 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℕ) : ℝ) =
      26 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * n * (50 * n + 1) := by
    have h2 : v153280 n * (v153280 n + 1) / 2 = 25 * n * (50 * n + 1) := by
      unfold v153280; exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    unfold w031808; rw [h2]; unfold v153280; push_cast; ring
  have w497236 : ((w226739 N n M : NNReal) : ℝ) = (Real.sqrt ((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold w226739
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by linarith) _), Real.rpow_neg (by linarith),
      Real.sqrt_eq_rpow]
  unfold w106401 w761646
  rw [w497236, hnp]
  rw [hnp] at w292249
  simp only [div_inv_eq_mul]
  simp only [v153280, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    at w292249 hK hP1 w572634 w571209 ⊢
  have hss : Real.sqrt ((N : ℝ) * n * M) * Real.sqrt ((N : ℝ) * n * M) = (N : ℝ) * n * M :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt ((N : ℝ) * n * M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  generalize hcc : w915061 w₀ ϖ = cc at *
  generalize w500724 : v888293 w₀ ϖ = w690420 at *
  generalize hsg : Real.sqrt ((N : ℝ) * n * M) = s at *
  generalize w676923 : (N : ℝ) * n * M = P at *
  generalize w375690 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d at *
  generalize w137398 : (2 : ℝ) ^ w334975 A x = T at *
  generalize w935674 : x ^ c₀ = S at *
  generalize hgg : (w334975 A x : ℝ) = g at *
  generalize w575453 : (n : ℝ) = m at *
  clear hx hxa hxb hxc hxd hx₁ hc0 w497236 hxe w353321 w658010 w557339
  have hm : (1 : ℝ) ≤ m := hn
  have hm0 : (0 : ℝ) < m := by linarith only [hm]
  have hs0 : (0 : ℝ) < s := by linarith only [hs1]
  have hP0 : (0 : ℝ) < P := by linarith only [hP1]
  have w579870 : (0 : ℝ) < d := by linarith only [w110546]
  have w404670 : (0 : ℝ) < T := by have := pow_pos hx0 7; linarith only [this, w122025]
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hxS, hx1]
  have hS0 : (0 : ℝ) < S := by linarith only [hS1]
  have w767044 : (0 : ℝ) < h := by linarith only [w420040]
  have w881253 : (0 : ℝ) ≤ lq := by have := pow_pos hx0 2; linarith only [this, w395500]
  have w132612 : 0 ≤ Real.log m := by linarith only [w555781]
  have hsP : s ≤ P := by
    have := mul_le_mul_of_nonneg_left hs1 hs0.le; linarith only [this, hss]
  have hε : (0 : ℝ) < δ / 488 := by positivity
  have w747348 : h * lq * (d * P * (50 * m + 1) * (4 * m)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    have w238005 : x ≤ x ^ 5 := le_self_pow₀ hx1 (by norm_num)
    have w450000 : d ≤ 128 * (δ / 488) * x ^ 5 := by
      have := mul_le_mul_of_nonneg_right w238005 (by positivity : (0 : ℝ) ≤ 128 * (δ / 488))
      linarith only [this, w735895]
    have w077900 : 8 * x ^ 2 * d ≤ 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) :=
      mul_le_mul_of_nonneg_left w450000 (by positivity)
    have w032811 : 1024 * x ^ 7 * (δ / 488) ≤ T * (δ / 488) := mul_le_mul_of_nonneg_right w122025 hε.le
    have w787885 : 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) = 1024 * x ^ 7 * (δ / 488) := by ring
    have w355960 : lq * d ≤ 2 * x ^ 2 * d := mul_le_mul_of_nonneg_right w603552 w579870.le
    have w203356 : T * (δ / 488) ≤ T * (δ / 488) * m := le_mul_of_one_le_right (by positivity) hm
    have w303567 : lq * d * 4 ≤ T * (δ / 488) * m := by linarith only [w077900, w032811, w787885, w355960, w203356]
    calc h * lq * (d * P * (50 * m + 1) * (4 * m))
        = (h * P * (50 * m + 1) * m) * (lq * d * 4) := by ring
      _ ≤ (h * P * (50 * m + 1) * m) * (T * (δ / 488) * m) :=
          mul_le_mul_of_nonneg_left w303567 (by positivity)
      _ = P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by ring
  have w076856 : 0 ≤ w690420 * m + Real.log x ^ 3 :=
    add_nonneg (mul_nonneg w672386 hm0.le) (pow_nonneg (by linarith only [w922451]) 3)
  have w583709 : 13 / 32 * d * (50 * m + 1) * T * h * W * (w690420 * m + Real.log x ^ 3) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (13 / 32 * d * w690420 + δ / 488) := by
    have w247127 : 13 / 32 * d * (50 * m + 1) * T * h * W * (w690420 * m + Real.log x ^ 3) ≤
        13 / 32 * d * (50 * m + 1) * T * h * (P * m) * (w690420 * m + Real.log x ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w571209 (by positivity)) w076856
    have w187560 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m)
    linarith only [w247127, w187560]
  have hTs : T / (64 * m) * s ≤ P * (50 * m + 1) * T * m ^ 2 := by
    have t1 : T / (64 * m) ≤ T := div_le_self w404670.le (by linarith only [hm])
    have t2 : 1 ≤ (50 * m + 1) * m ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hm]) (one_le_pow₀ hm)
    calc T / (64 * m) * s ≤ T * P := mul_le_mul t1 hsP hs0.le w404670.le
      _ ≤ T * P * ((50 * m + 1) * m ^ 2) := le_mul_of_one_le_right (by positivity) t2
      _ = P * (50 * m + 1) * T * m ^ 2 := by ring
  have hY : S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 ≤ δ / 488 * h := by
    have p1 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have p2 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have w042049 : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have w182631 : S ^ 48 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    have w087246 : g * S ^ 46 ≤ (4 * A + 25) * S * S ^ 46 :=
      mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hxS (by linarith only [hA])))
        (by positivity)
    have q0 : x * (δ / 488) ≤ δ / 488 * S := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxS hε.le
    have w105579 : (4 * A + 28) * S ^ 47 ≤ δ / 488 * S * S ^ 47 :=
      mul_le_mul_of_nonneg_right (hxA.trans q0) (by positivity)
    have e1 : (4 * A + 25) * S * S ^ 46 = (4 * A + 25) * S ^ 47 := by ring
    have e2 : δ / 488 * S * S ^ 47 = δ / 488 * S ^ 48 := by ring
    have w358612 : δ / 488 * S ^ 48 ≤ δ / 488 * h := mul_le_mul_of_nonneg_left (w182631.trans w926722) hε.le
    linarith only [p1, p2, w042049, w087246, w105579, w358612, e1, e2]
  have w597482 : 0 ≤ S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 := by positivity
  have w810668 : T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    calc _ ≤ (P * (50 * m + 1) * T * m ^ 2) * (δ / 488 * h) :=
          mul_le_mul hTs hY w597482 (by positivity)
      _ = _ := by ring
  have hy1 : 1 ≤ 2 * h * S ^ 5 * s := by
    have h0 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h1 : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le w420040 h0
    have h2 : 1 ≤ h * S ^ 5 * s := one_le_mul_of_one_le_of_one_le h1 hs1
    linarith only [h2]
  have w966046 : 0 ≤ h * s * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 * s) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg hy1))
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ 4050 * d * m ^ 4 := by
    have hdm : 1 ≤ d * m ^ 4 := one_le_mul_of_one_le_of_one_le w110546 (one_le_pow₀ hm)
    nlinarith only [sq_nonneg (ν - (3 * eL + 2)), mul_nonneg w027846 (by linarith only [w467043] : (0 : ℝ) ≤ 1 - eL), w467043, w027846, w678936, hdm]
  have hr : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt w767044.le
  have w081175 : S ^ 25 ≤ Real.sqrt h := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ S ^ 25)]
    exact Real.sqrt_le_sqrt (by calc (S ^ 25) ^ 2 = S ^ 50 := by ring
                                   _ ≤ h := w926722)
  have w289965 : Real.log (2 * h * S ^ 5 * s) ≤ 2 * (Real.sqrt h * S ^ 4) := by
    have hy0 : 0 < 2 * h * S ^ 5 * s := by linarith only [hy1]
    have l1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at l1
    have w079641 : Real.sqrt (2 * h * S ^ 5 * s) ≤ Real.sqrt h * S ^ 4 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt h * S ^ 4)]
      apply Real.sqrt_le_sqrt
      have e : (Real.sqrt h * S ^ 4) ^ 2 = h * S ^ 8 := by
        rw [mul_pow, Real.sq_sqrt w767044.le]; ring
      rw [e]
      have u0 : 2 * s ≤ S * S := mul_le_mul (by linarith only [hxS, hx3] : (2 : ℝ) ≤ S) (hsP.trans w572634) hs0.le hS0.le
      have u1 := mul_le_mul_of_nonneg_left u0 (by positivity : (0 : ℝ) ≤ S ^ 5)
      have w780697 : S ^ 7 ≤ S ^ 8 := pow_le_pow_right₀ hS1 (by norm_num)
      have w991243 : S ^ 5 * (S * S) = S ^ 7 := by ring
      have u4 := mul_le_mul_of_nonneg_left (show S ^ 5 * (2 * s) ≤ S ^ 8 by linarith only [u1, w780697, w991243]) w767044.le
      linarith only [u4]
    linarith only [l1, w079641]
  have w877012 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤ δ / 488 * h := by
    have v1 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤
        |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w289965 (by positivity)) (abs_nonneg _)
    have v2 : 2 * |cc| ≤ δ / 488 * S := by
      have := mul_le_mul_of_nonneg_right hxS hε.le
      linarith only [this, w859508, abs_nonneg cc]
    have v3 : S ^ 10 ≤ Real.sqrt h := (pow_le_pow_right₀ hS1 (by norm_num)).trans w081175
    have w490815 : 2 * |cc| * S ^ 9 ≤ δ / 488 * S ^ 10 := by
      have := mul_le_mul_of_nonneg_right v2 (by positivity : (0 : ℝ) ≤ S ^ 9)
      calc 2 * |cc| * S ^ 9 ≤ δ / 488 * S * S ^ 9 := this
        _ = δ / 488 * S ^ 10 := by ring
    have w269817 : δ / 488 * S ^ 10 * Real.sqrt h ≤ δ / 488 * Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v3 hε.le) (Real.sqrt_nonneg h)
    have v6 := mul_le_mul_of_nonneg_right w490815 (Real.sqrt_nonneg h)
    have hr' : δ / 488 * Real.sqrt h * Real.sqrt h = δ / 488 * h := by rw [mul_assoc, hr]
    have w089285 : |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) = 2 * |cc| * S ^ 9 * Real.sqrt h := by ring
    linarith only [v1, w269817, v6, hr', w089285]
  have w110080 : T / (64 * m) * s * (|cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s))) ≤
      P * (50 * m + 1) * T * m ^ 2 * (δ / 488 * h) :=
    mul_le_mul hTs w877012 (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg hy1)))
      (by positivity)
  have w962563 : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (81 / 64 * d * |cc|) := by
    have w617143 : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) =
        T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) := by rw [← hss]; ring
    have w020316 : T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) ≤
        T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) := by gcongr
    have w209388 : T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) =
        4050 / 64 * (T * P * |cc| * h * d * m ^ 3) := by field_simp
    have w574720 : 0 ≤ T * P * |cc| * h * d * m ^ 2 := by positivity
    rw [w617143]; linarith only [w020316, w209388, w574720]
  have w021823 : 13 / 32 * d * (50 * m + 1) * T * W ≤ w464435 + d * P * (50 * m + 1) * (4 * m) := by
    have e : T / (64 * m) * (26 * d * m * (50 * m + 1)) * W = 13 / 32 * d * (50 * m + 1) * T * W := by
      field_simp; ring
    linarith only [w292249, e]
  have m1 := mul_le_mul_of_nonneg_left w021823 (by positivity : (0 : ℝ) ≤ h * lq)
  have w066881 := mul_le_mul_of_nonneg_left w935724
    (by positivity : (0 : ℝ) ≤ 13 / 32 * d * (50 * m + 1) * T * h * W)
  have w807989 := mul_le_mul_of_nonneg_right (le_abs_self cc) w966046
  have w177201 := mul_le_mul_of_nonneg_left w807989 (by positivity : (0 : ℝ) ≤ T / (64 * m) * s)
  have f1 := mul_le_mul_of_nonneg_left w555781 (by positivity : (0 : ℝ) ≤ d * w690420)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) w132612) w579870.le
  have w207706 := mul_le_mul_of_nonneg_left w555781 (by positivity : (0 : ℝ) ≤ d * |cc|)
  have w816711 := mul_le_mul_of_nonneg_left w922451 hε.le
  have g1 : 0 ≤ d * w690420 * Real.log m := mul_nonneg (by positivity) w132612
  have g2 : 0 ≤ d * |C| * Real.log m := mul_nonneg (by positivity) w132612
  have w731638 : 0 ≤ d * |cc| * Real.log m := mul_nonneg (by positivity) w132612
  have w969539 : 0 ≤ d * Real.log m := mul_nonneg w579870.le w132612
  have w120277 : 0 ≤ δ * Real.log x := mul_nonneg hδ.le (by linarith)
  have w512847 : 13 / 32 * d * w690420 + 13 / 32 * d * C * Real.log m + 81 / 64 * d * |cc| +
      13 / 32000 * δ * Real.log x + 4 * (δ / 488) ≤
      (1000 * d * (|C| + w690420 + |cc| + 1) * Real.log m + δ * Real.log x) / 61 := by
    linarith only [f1, f2, w207706, w816711, g1, g2, w731638, w969539, w120277]
  have hWp : 0 ≤ 1000 * d * (|C| + w690420 + |cc| + 1) * Real.log m + δ * Real.log x :=
    add_nonneg (mul_nonneg (by positivity) w132612) w120277
  have w987613 := mul_le_mul_of_nonneg_left w512847 (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m ^ 2)
  have hB : P * (50 * m + 1) * T * h * m ^ 2 / 61 ≤ K₀ * h * m ^ 2 := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ h * m ^ 2)
    linarith only [this]
  have w330328 := mul_le_mul_of_nonneg_right hB hWp
  have w694113 : 13 / 32 * d * (50 * m + 1) * T *
      (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) =
      P * (50 * m + 1) * T * h * m ^ 2 *
        (13 / 32 * d * C * Real.log m + 13 / 32000 * δ * Real.log x) := by
    field_simp; ring
  have w936455 : s ≠ 0 := hs0.ne'
  have w960645 : m ≠ 0 := hm0.ne'
  calc _ = 13 / 32 * d * (50 * m + 1) * T * (h * W * w003666) +
        13 / 32 * d * (50 * m + 1) * T *
          (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) +
        T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) +
        T / (64 * m) * s * (cc * (h * s * (ν + 3 * eL + 2) ^ 2 +
          S ^ 5 * Real.log (2 * h * S ^ 5 * s))) := by
        field_simp; ring
    _ ≤ _ := by
        linarith only [m1, w066881, w747348, w583709, w694113, w810668, w177201, w962563, w110080, w987613, w330328]

end w920300.v493898.w279984
