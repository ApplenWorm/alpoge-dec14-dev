module
public import P.M34272
public import P.M21736
public import P.M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w859960

open w920300.Filter
open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w529934 {a T : ℝ} (ha : 0 ≤ a) (h : a ^ 1000 ≤ T) : a ≤ T ^ (1 / 1000 : ℝ) := by
  calc a = (a ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem w671604 (sc : w816080) (hT : 62500 ≤ sc.T) : 250 / sc.T ≤ w648824.v670591 sc 6 := by
  have w404670 : 0 < sc.T := by linarith
  have hs : (250 : ℝ) ≤ Real.sqrt sc.T := by
    have := Real.abs_le_sqrt (show (250 : ℝ) ^ 2 ≤ sc.T by norm_num; linarith)
    rwa [abs_of_pos (by norm_num)] at this
  have w217862 : 0 < Real.sqrt sc.T := by linarith
  have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ w648824.v670591 sc 6 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 250 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg w404670.le, ← Real.sqrt_eq_rpow, div_le_iff₀ w404670]
    have w941848 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt w404670.le
    calc (250 : ℝ) ≤ Real.sqrt sc.T := hs
      _ = (Real.sqrt sc.T)⁻¹ * sc.T := by
        rw [eq_inv_mul_iff_mul_eq₀ w217862.ne']; exact w941848
  exact h2.trans h1

theorem w712981 (sc : w816080) (hT : 100 ≤ sc.T) : 2 * (sc.T ^ 2)⁻¹ ≤ w648824.v670591 sc 7 := by
  have w404670 : 0 < sc.T := by linarith
  have hi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have w802658 : 0 ≤ sc.T⁻¹ := inv_nonneg.mpr w404670.le
  have h1 : sc.T ^ (-1 : ℝ) ≤ w648824.v670591 sc 7 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have e : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
  rw [e]
  nlinarith

theorem w652066 {o a Θ : ℝ} (ho : 0 < o) (ha : 1 ≤ a) (hlo : Real.log o⁻¹ ≤ Θ)
    (w814100 : a ≤ Θ ^ 2 / 2) (hΘ : 100 ≤ Θ) : Real.log (o / a)⁻¹ ≤ Θ ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [inv_div, div_eq_mul_inv, Real.log_mul ha0.ne' (inv_pos.mpr ho).ne']
  have : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  nlinarith

theorem w899114 {A κ Θ : ℝ} {j C : ℕ} (hΘ : 100 ≤ Θ) (hA : 1 ≤ A) (w403622 : Real.log A ≤ Θ) (w821773 : 1 ≤ C)
    (w641282 : (C : ℝ) ≤ Θ) (w169478 : 1 ≤ κ) (w263410 : κ ≤ Θ) (hj1 : 1 ≤ j) (w128604 : (j : ℝ) ≤ Θ) :
    1 ≤ A * (C : ℝ) ^ j * (κ * j) ^ C ∧ Real.log (3 * (A * (C : ℝ) ^ j * (κ * j) ^ C)) ≤ 4 * Θ ^ 3 := by
  have w902090 : (1 : ℝ) ≤ C := by exact_mod_cast w821773
  have w574162 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have w020744 : 1 ≤ κ * j := one_le_mul_of_one_le_of_one_le w169478 w574162
  have hP1 : 1 ≤ (C : ℝ) ^ j := one_le_pow₀ w902090
  have hP2 : 1 ≤ (κ * j) ^ C := one_le_pow₀ w020744
  have w261986 : 1 ≤ A * (C : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hA hP1
  refine ⟨one_le_mul_of_one_le_of_one_le w261986 hP2, ?_⟩
  have n1 : A * (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos w261986).ne'
  have w570428 : (κ * j) ^ C ≠ 0 := (lt_of_lt_of_le one_pos hP2).ne'
  have w074350 : A * (C : ℝ) ^ j * (κ * j) ^ C ≠ 0 := mul_ne_zero n1 w570428
  have w809400 : A ≠ 0 := by linarith
  have w888237 : (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  rw [Real.log_mul (by norm_num) w074350, Real.log_mul n1 w570428, Real.log_mul w809400 w888237, Real.log_pow, Real.log_pow]
  have w166225 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have w013515 : Real.log C ≤ Θ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w243735 : Real.log (κ * j) ≤ Θ ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < κ * j by linarith)
    have : κ * j ≤ Θ * Θ := mul_le_mul w263410 w128604 (by linarith) (by linarith)
    nlinarith
  have w474160 : 0 ≤ Real.log C := Real.log_nonneg w902090
  have w514159 : 0 ≤ Real.log (κ * j) := Real.log_nonneg w020744
  have e1 : (j : ℝ) * Real.log C ≤ Θ * Θ := mul_le_mul w128604 w013515 w474160 (by linarith)
  have e2 : (C : ℝ) * Real.log (κ * j) ≤ Θ * Θ ^ 2 := mul_le_mul w641282 w243735 w514159 (by linarith)
  have w087246 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have w105579 : Θ ≤ Θ ^ 3 := by nlinarith
  have w358612 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have w862949 : (2 : ℝ) ≤ Θ ^ 3 := by nlinarith
  linarith

theorem w667985 {w : w883580.w178017} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)}
    (hinj : Function.Injective (w877402 𝓔 N)) {w223642 Θ δ : ℝ} (h1 : 1 ≤ w223642)
    (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (hΘ : 100 ≤ Θ) (w428159 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2)
    (w633280 : Real.log (3 * w223642) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (w364971 : Real.log δ⁻¹ ≤ Θ ^ 2)
    (X : w131897 → w799124 𝓔 N) (hX : w369767 X) :
    ∃ u : w.A.M.F, w032032 u (Θ ^ 8) ∧ dist u (w851296 w.A.tow058570 X) ≤ δ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have w134156 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have w732630 : 0 < σ := by linarith
  have hH : w357961.w080701.H X ≤ σ ^ 2 := by
    have hb := w920300.Filter.w331165.w321104 hinj h1 hR X hX
    have w308160 : 0 ≤ Real.log (3 * w223642) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * w223642) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul w428159 w633280 w308160 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have w694113 : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  obtain ⟨y, hy, w590547, -⟩ := w254753 w.w727006 (Z := X) hX.1 hσ1 hδ hδ1 hH
  refine ⟨y, hy.range.mono ?_, w590547⟩
  have hL : Real.log (σ / δ) = Real.log σ + Real.log δ⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul w732630.ne' (inv_pos.mpr hδ).ne']
  have w355694 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos w732630
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have w911673 : 0 ≤ Θ ^ 6 := by positivity
  calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 3) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 120 * Θ ^ 6 := by rw [hσ]; ring
    _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right (by nlinarith) w911673
    _ = Θ ^ 8 := by ring

theorem w083807 {w : w883580.w178017} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)}
    (hinj : Function.Injective (w877402 𝓔 N)) {w223642 Θ δ : ℝ} (h1 : 1 ≤ w223642)
    (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (hΘ : 100 ≤ Θ) (hm1 : 1 ≤ m) (w394628 : (m : ℝ) ≤ Θ)
    (w428159 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2) (w633280 : Real.log (3 * w223642) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w364971 : Real.log δ⁻¹ ≤ Θ ^ 2) (v : v617641) (X : w131897 → w799124 𝓔 N) (hX : w369767 X) :
    ∃ u : w.A.M.F, w032032 u (Θ ^ 10) ∧ dist u ((v211162 (w := w) m v (w877402 𝓔 N)).Y X) ≤ δ := by
  have w293533 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have w134156 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have w732630 : 0 < σ := by linarith
  have w873795 : (κ : ℝ) * (m + 1) * Real.log (3 * w223642) ≤ σ ^ 2 := by
    have w308160 : 0 ≤ Real.log (3 * w223642) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * w223642) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul w428159 w633280 w308160 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have w694113 : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  have w522544 : 0 < δ / m := div_pos hδ hm0
  have w855776 : δ / m ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have h := w920300.w098372.w214624 (w := w) hinj h1 hR v 1 hσ1 w873795 w522544 w855776
  obtain ⟨u, hu, hd⟩ := h X hX
  have hL : Real.log (σ / (δ / m)) = Real.log σ + Real.log m + Real.log δ⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv, Real.log_mul (mul_pos w732630 hm0).ne' (inv_pos.mpr hδ).ne',
      Real.log_mul w732630.ne' hm0.ne']
  have w355694 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos w732630
  have hlm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hA : 1 + Real.log (σ / (δ / m)) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ + Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have hr : ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m))))) ≤ Θ ^ 10 := by
    rw [NNReal.coe_one, one_mul]
    have w456038 : 20 * σ * (1 + Real.log (σ / (δ / m))) ≤ 20 * σ * (3 * Θ ^ 3) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have w671926 : 0 ≤ 20 * σ * (1 + Real.log (σ / (δ / m))) := by
      have : 0 ≤ Real.log (σ / (δ / m)) := by
        rw [hL]
        have a1 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
        have a2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg w293533
        have a3 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
        linarith
      positivity
    have w475049 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m)))) ≤ Θ * (20 * σ * (3 * Θ ^ 3)) :=
      mul_le_mul w394628 w456038 w671926 (by linarith)
    have w303567 : Θ * (20 * σ * (3 * Θ ^ 3)) = 120 * Θ ^ 7 := by rw [hσ]; ring
    have h7 : 0 ≤ Θ ^ 7 := by positivity
    have w824431 : 120 * Θ ^ 7 ≤ Θ ^ 10 := by
      have w931234 : Θ ^ 10 = Θ ^ 3 * Θ ^ 7 := by ring
      have h120 : (120 : ℝ) ≤ Θ ^ 3 := by nlinarith
      rw [w931234]; exact mul_le_mul_of_nonneg_right h120 h7
    linarith
  refine ⟨u, hu.mono hr, ?_⟩
  change dist u ((1 : ℝ≥0) • (v211162 (w := w) m v (w877402 𝓔 N)).Y X) ≤ ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (δ / m)) at hd
  have e : (m : ℝ) * (δ / m) = δ := by field_simp
  rw [one_smul, NNReal.coe_one, one_mul, e] at hd
  exact hd

end w920300.v193216.w058697.w859960

