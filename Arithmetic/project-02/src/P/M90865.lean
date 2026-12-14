import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

def w149982 (u : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (‖u‖ * (1 + ‖u‖) ^ 3))

theorem w523898 : ∫⁻ u, w149982 u < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have w167635 : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • w149982 (Complex.polarCoord.symm p) ≤
        ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) * Set.indicator (Set.Ioo (-π) π) 1 p.2 := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨h1, h2⟩ := hp
    have w860464 : (0 : ℝ) < p.1 := h1
    rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one, w149982, Complex.norm_polarCoord_symm,
      abs_of_pos w860464, smul_eq_mul, ← ENNReal.ofReal_mul w860464.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, abs_of_pos w860464, Real.rpow_neg (by positivity)]
    have : (1 + p.1) ^ (3 : ℝ) = (1 + p.1) ^ (3 : ℕ) := by norm_cast
    rw [this]
    apply le_of_eq
    field_simp
  have hG : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num)
  have hH : ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioo]
    simp
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • w149982 (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_mono' hT w167635
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_le_lintegral _ _
    _ = (∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) *
          ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul
          (show AEMeasurable (fun x : ℝ => ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) volume by
            fun_prop)
          ((measurable_one.indicator measurableSet_Ioo).aemeasurable)
    _ < ⊤ := ENNReal.mul_lt_top hG hH

theorem w073402 {W x y : ℂ} {K : ℝ} (hK : 0 ≤ K) (hx : W ≠ x) (hy : W ≠ y)
    (hxy : ‖x‖ ≤ K * ‖x - y‖) :
    ‖W‖ / (‖W - x‖ * ‖W - y‖) ≤ (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) := by
  have hA : 0 < ‖W - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hB : 0 < ‖W - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : ‖W‖ ≤ ‖W - x‖ + ‖x‖ := by
    have := norm_sub_norm_le W x; linarith
  have h2 : ‖x - y‖ ≤ ‖W - x‖ + ‖W - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x W y
    rw [norm_sub_rev x W] at this; exact this
  have e : (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) =
      (K + 1) * (‖W - x‖ + ‖W - y‖) / (‖W - x‖ * ‖W - y‖) := by
    field_simp; ring
  rw [e, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

theorem w022617 {W a b c : ℂ} {K : ℝ} (hK : 0 ≤ K) (ha : W ≠ a) (hb : W ≠ b)
    (hc : W ≠ c) (hab : ‖a‖ ≤ K * ‖a - b‖) (hac : ‖a‖ ≤ K * ‖a - c‖) (hbc : ‖b‖ ≤ K * ‖b - c‖) :
    ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) ≤
      (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by
  have hA : 0 < ‖W - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hB : 0 < ‖W - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hC : 0 < ‖W - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hC' := hC.ne'
  have e : ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) =
      ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖) := by
    field_simp
  have h1 := w073402 hK ha hb hab
  have h2 := w073402 hK ha hc hac
  have h3 := w073402 hK hb hc hbc
  rw [e]
  calc ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖)
      ≤ (K + 1) * (1 / ‖W - a‖ + 1 / ‖W - b‖) * (‖W‖ / ‖W - c‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (K + 1) * (‖W‖ / (‖W - a‖ * ‖W - c‖) + ‖W‖ / (‖W - b‖ * ‖W - c‖)) := by
        field_simp
    _ ≤ (K + 1) * ((K + 1) * (1 / ‖W - a‖ + 1 / ‖W - c‖) +
          (K + 1) * (1 / ‖W - b‖ + 1 / ‖W - c‖)) := by
        gcongr
    _ = (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by ring

def w236930 (u : ℂ) : ℝ := 1 / (‖u‖ * (1 + ‖u‖) ^ 3)

theorem w831613 (u : ℂ) : 0 ≤ w236930 u := by
  unfold w236930; positivity

theorem w259222 {W : ℂ} (r : Fin 4 → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖r i - r j‖) (hW : ∀ i, W ≠ r i) :
    ∏ i, 1 / ‖W - r i‖ ≤ (4 / δ) ^ 3 * ∑ i, w236930 (W - r i) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖W - r i‖) Finset.univ_nonempty
  have hm0 : 0 < ‖W - r j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW j))
  have w965006 : ∀ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ ≤ 4 / (δ * (1 + ‖W - r j‖)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have h1 := hsep i j hij
    have h2 : ‖r i - r j‖ ≤ ‖W - r i‖ + ‖W - r j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (r i) W (r j)
      rwa [norm_sub_rev (r i) W] at this
    have h3 := hj i (Finset.mem_univ _)
    have hpos : 0 < ‖W - r i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW i))
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hδ2) hm0.le]
  calc ∏ i, 1 / ‖W - r i‖ = 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    _ ≤ 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, (4 / (δ * (1 + ‖W - r j‖))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity) w965006)
          (by positivity)
    _ = (4 / δ) ^ 3 * w236930 (W - r j) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp only [Finset.card_univ, Fintype.card_fin, w236930]
        have h1 : 0 < 1 + ‖W - r j‖ := by positivity
        rw [div_pow, div_pow]
        field_simp
        rw [show (4 : ℕ) - 1 = 3 from rfl, mul_pow]
        ring
    _ ≤ (4 / δ) ^ 3 * ∑ i, w236930 (W - r i) := by
        gcongr
        exact Finset.single_le_sum (f := fun i => w236930 (W - r i))
          (fun i _ => w831613 _) (Finset.mem_univ j)

def w975969 : ℂ := ⟨1 / 2, √2 / 2⟩

def w596715 : ℂ := ⟨1 / 2, -(√2 / 2)⟩

def w938266 (u : ℝ) : ℝ := √(3 * u - 4 * u ^ 2)

def w679564 (u : ℝ) : ℝ := √((1 - 2 * u) ^ 2 - u)

def w966900 (u : ℝ) : ℂ := ⟨2 * u, w938266 u⟩

def w592594 (u : ℝ) : ℂ := ⟨2 * u, -w938266 u⟩

def w588080 (u : ℝ) : ℝ := -(1 - 2 * u) + w679564 u

def w254743 (u : ℝ) : ℝ := -(1 - 2 * u) - w679564 u

theorem w583722 (W : ℂ) : (W - w975969) * (W - w596715) = W ^ 2 - W + 3 / 4 := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [w975969, w596715, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((√2 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq + (1 / 4) * hs

theorem w196668 {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (W : ℂ) :
    (W - w966900 u) * (W - w592594 u) = W ^ 2 - 4 * u * W + 3 * u := by
  have hb : ((w938266 u : ℝ) : ℂ) ^ 2 = 3 * u - 4 * u ^ 2 := by
    rw [← Complex.ofReal_pow, w938266, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [w966900, w592594, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((w938266 u : ℝ) : ℂ) ^ 2)) * Complex.I_sq + hb

theorem w533097 {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 8) (W : ℂ) :
    (W - w588080 u) * (W - w254743 u) = W ^ 2 + (2 - 4 * u) * W + u := by
  have hn : ((w679564 u : ℝ) : ℂ) ^ 2 = (1 - 2 * u) ^ 2 - u := by
    rw [← Complex.ofReal_pow, w679564, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [w588080, w254743]
  push_cast
  linear_combination -hn

theorem w823674 {t : ℕ} (ht : 200 ≤ t) (W : ℂ) :
    (v220501 (t : ℂ)).eval (1 - W) = ((t : ℂ) + 1) ^ 2 * 4 *
      ((W - w975969) * (W - w596715)) *
      ((W - w966900 (1 / ((t : ℝ) + 1))) * (W - w592594 (1 / ((t : ℝ) + 1)))) *
      ((W - w588080 (1 / ((t : ℝ) + 1))) * (W - w254743 (1 / ((t : ℝ) + 1)))) := by
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hu1 : 1 / ((t : ℝ) + 1) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [w583722, w196668 hu0 (by linarith), w533097 hu0 hu1]
  have w713276 : (t : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero t
  simp only [v220501, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat,
    eval_one]
  push_cast
  field_simp
  ring

def w151557 (u : ℝ) (x W : ℂ) : ℝ :=
  ∑ j, w236930 (W - ![x, w975969, w596715, (w254743 u : ℂ)] j)

theorem w211694 (x : ℂ) (d : ℝ) (hx1 : -1 / 4 ≤ x.re) (hx2 : x.re ≤ 1 / 4)
    (hd : d ≤ -1 / 2) (i j : Fin 4) (hij : i ≠ j) :
    1 / 4 ≤ ‖![x, w975969, w596715, (d : ℂ)] i -
      ![x, w975969, w596715, (d : ℂ)] j‖ := by
  have w795422 : ∀ p q : ℂ, (1 / 4 ≤ p.re - q.re ∨ 1 / 4 ≤ q.re - p.re) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_re_le_norm (p - q))
    rw [Complex.sub_re]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.re - q.re); linarith
  have w588651 : ∀ p q : ℂ, (1 / 4 ≤ p.im - q.im ∨ 1 / 4 ≤ q.im - p.im) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_im_le_norm (p - q))
    rw [Complex.sub_im]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.im - q.im); linarith
  have hs : (1 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (apply w795422; simp [w975969, w596715]; first | (left; linarith) | (right; linarith))
    | (apply w588651; simp [w975969, w596715]; first | (left; linarith) | (right; linarith))

theorem w629313 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) :
    ‖w966900 u‖ ≤ 2 * ‖w966900 u - w592594 u‖ ∧
    ‖w966900 u‖ ≤ 2 * ‖w966900 u - (w588080 u : ℂ)‖ ∧
    ‖w592594 u‖ ≤ 2 * ‖w592594 u - (w588080 u : ℂ)‖ ∧
    -1 / 4 ≤ w588080 u ∧ w588080 u ≤ 0 ∧ w254743 u ≤ -1 / 2 ∧
    0 ≤ 2 * u ∧ 2 * u ≤ 1 / 4 := by
  have w055743 : 0 ≤ w938266 u := Real.sqrt_nonneg _
  have hb2 : w938266 u ^ 2 = 3 * u - 4 * u ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2u : 2 * u ≤ w938266 u := (Real.le_sqrt (by linarith) (by nlinarith)).2 (by nlinarith)
  have w143865 : 0 ≤ w679564 u := Real.sqrt_nonneg _
  have hn2 : w679564 u ^ 2 = (1 - 2 * u) ^ 2 - u := Real.sq_sqrt (by nlinarith)
  have hna : w679564 u ≤ 1 - 2 * u := by nlinarith
  have hnb : 3 / 4 - 2 * u ≤ w679564 u := by nlinarith
  have hA : ‖w966900 u‖ ≤ 2 * w938266 u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [w966900]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg w055743]; linarith
  have hB : ‖w592594 u‖ ≤ 2 * w938266 u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [w592594]
    rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg w055743]; linarith
  have hAB : 2 * w938266 u ≤ ‖w966900 u - w592594 u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, w966900, w592594]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
  have hAC : w938266 u ≤ ‖w966900 u - (w588080 u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, w966900, Complex.ofReal_im, sub_zero]
    exact le_abs_self _
  have hBC : w938266 u ≤ ‖w592594 u - (w588080 u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, w592594, Complex.ofReal_im, sub_zero, abs_neg]
    exact le_abs_self _
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith, by linarith⟩
  · simp only [w588080]; linarith
  · simp only [w588080]; linarith
  · simp only [w254743]; linarith

theorem w997828 (u : ℝ) (x W : ℂ) : 0 ≤ w151557 u x W :=
  Finset.sum_nonneg fun _ _ => w831613 _

theorem w577828 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) {W : ℂ}
    (h1 : W ≠ w975969) (h2 : W ≠ w596715) (ha : W ≠ w966900 u)
    (hb : W ≠ w592594 u) (hc : W ≠ (w588080 u : ℂ)) (hd : W ≠ (w254743 u : ℂ)) :
    ‖W‖ ^ 2 / (4 * ((‖W - w975969‖ * ‖W - w596715‖) *
      (‖W - w966900 u‖ * ‖W - w592594 u‖) *
      (‖W - (w588080 u : ℂ)‖ * ‖W - (w254743 u : ℂ)‖))) ≤
    18432 * (w151557 u (w966900 u) W + w151557 u (w592594 u) W +
      w151557 u (w588080 u) W) := by
  obtain ⟨hab, hac, hbc, hc1, w009678, w110546, hr1, w367731⟩ := w629313 hu0 hu1
  have w513889 := w022617 (K := 2) (by norm_num) ha hb hc hab hac hbc
  have four : ∀ x : ℂ, -1 / 4 ≤ x.re → x.re ≤ 1 / 4 → W ≠ x →
      ∏ i, 1 / ‖W - ![x, w975969, w596715, (w254743 u : ℂ)] i‖ ≤
        (4 / (1 / 4)) ^ 3 * w151557 u x W := by
    intro x hx1 hx2 hx
    refine w259222 _ (by norm_num) (by norm_num)
      (w211694 x _ hx1 hx2 w110546) ?_
    intro i; fin_cases i <;> simpa
  have w417289 := four (w966900 u) (by simp [w966900]; linarith)
    (by simp [w966900]; linarith) ha
  have w664428 := four (w592594 u) (by simp [w592594]; linarith)
    (by simp [w592594]; linarith) hb
  have w609625 := four (w588080 u) (by simp; linarith) (by simp; linarith) hc
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at w417289 w664428 w609625
  have w753068 : 0 ≤ w151557 u (w966900 u) W :=
    Finset.sum_nonneg fun j _ => w831613 _
  have w508236 : 0 ≤ w151557 u (w592594 u) W :=
    Finset.sum_nonneg fun j _ => w831613 _
  have Sc : 0 ≤ w151557 u (w588080 u) W :=
    Finset.sum_nonneg fun j _ => w831613 _
  have n1 : 0 < ‖W - w975969‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have w570428 : 0 < ‖W - w596715‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  have w173738 : 0 < ‖W - w966900 u‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have nb : 0 < ‖W - w592594 u‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have w597550 : 0 < ‖W - (w588080 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have nd : 0 < ‖W - (w254743 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  calc ‖W‖ ^ 2 / (4 * ((‖W - w975969‖ * ‖W - w596715‖) *
        (‖W - w966900 u‖ * ‖W - w592594 u‖) *
        (‖W - (w588080 u : ℂ)‖ * ‖W - (w254743 u : ℂ)‖)))
      = ‖W‖ ^ 2 / (‖W - w966900 u‖ * ‖W - w592594 u‖ * ‖W - (w588080 u : ℂ)‖) *
        (1 / (4 * (‖W - w975969‖ * ‖W - w596715‖ * ‖W - (w254743 u : ℂ)‖))) := by
        field_simp
    _ ≤ ((2 + 1) ^ 2 * (1 / ‖W - w966900 u‖ + 1 / ‖W - w592594 u‖ +
          2 / ‖W - (w588080 u : ℂ)‖)) *
        (1 / (4 * (‖W - w975969‖ * ‖W - w596715‖ * ‖W - (w254743 u : ℂ)‖))) :=
        mul_le_mul_of_nonneg_right w513889 (by positivity)
    _ = (9 / 4) * (1 / ‖W - w966900 u‖ * (1 / ‖W - w975969‖) *
          (1 / ‖W - w596715‖) * (1 / ‖W - (w254743 u : ℂ)‖) +
        1 / ‖W - w592594 u‖ * (1 / ‖W - w975969‖) *
          (1 / ‖W - w596715‖) * (1 / ‖W - (w254743 u : ℂ)‖) +
        2 * (1 / ‖W - (w588080 u : ℂ)‖ * (1 / ‖W - w975969‖) *
          (1 / ‖W - w596715‖) * (1 / ‖W - (w254743 u : ℂ)‖))) := by
        field_simp
        ring
    _ ≤ 18432 * (w151557 u (w966900 u) W + w151557 u (w592594 u) W +
        w151557 u (w588080 u) W) := by
        norm_num at w417289 w664428 w609625 ⊢
        nlinarith

theorem w670689 : Measurable w149982 := by
  unfold w149982; fun_prop

theorem w663526 (z q : ℂ) :
    w149982 (z - (1 - q)) = ENNReal.ofReal (w236930 ((1 - z) - q)) := by
  unfold w149982 w236930
  rw [show z - (1 - q) = -((1 - z) - q) by ring, norm_neg]

theorem w466081 (P : Fin 4 → ℂ) :
    ∫⁻ z, ∑ j, w149982 (z - (1 - P j)) = 4 * ∫⁻ u, w149982 u := by
  rw [lintegral_finsetSum (f := fun j z => w149982 (z - (1 - P j))) _
    (fun j _ => w670689.comp (measurable_sub_const _))]
  simp only [lintegral_sub_right_eq_self w149982]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem w520112 (u : ℝ) (x z : ℂ) :
    ∑ j, w149982 (z - (1 - ![x, w975969, w596715, (w254743 u : ℂ)] j)) =
      ENNReal.ofReal (w151557 u x (1 - z)) := by
  rw [w151557, ENNReal.ofReal_sum_of_nonneg (fun j _ => w831613 _)]
  simp only [w663526]

theorem w939023 : w766927 := by
  obtain ⟨κ, w336326, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∫⁻ u, w149982 u = ENNReal.ofReal κ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal w523898.ne).symm⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (884736 * κ)
  refine ⟨n + 1, 200, by omega, fun t ht => ?_⟩
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / ((t : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 200 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfin : ({1 - w975969, 1 - w596715, 1 - w966900 u, 1 - w592594 u,
      1 - (w588080 u : ℂ), 1 - (w254743 u : ℂ)} : Set ℂ).Finite := Set.toFinite _
  have hae := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero (volume : Measure ℂ))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ᵐ z ∂(volume : Measure ℂ),
      ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 / ‖(v220501 (t : ℂ)).eval z‖ₑ ≤
      ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, w149982 (z - (1 - ![w966900 u, w975969, w596715,
            (w254743 u : ℂ)] j)) +
         ∑ j, w149982 (z - (1 - ![w592594 u, w975969, w596715,
            (w254743 u : ℂ)] j)) +
         ∑ j, w149982 (z - (1 - ![(w588080 u : ℂ), w975969, w596715,
            (w254743 u : ℂ)] j))) := by
    filter_upwards [hae] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨w617143, w020316, w276667, w965372, zc, w084346⟩ := hz
    have w247127 : 1 - z ≠ w975969 := fun h => w617143 (by rw [← h]; ring)
    have w187560 : 1 - z ≠ w596715 := fun h => w020316 (by rw [← h]; ring)
    have w354588 : 1 - z ≠ w966900 u := fun h => w276667 (by rw [← h]; ring)
    have w821038 : 1 - z ≠ w592594 u := fun h => w965372 (by rw [← h]; ring)
    have w127315 : 1 - z ≠ (w588080 u : ℂ) := fun h => zc (by rw [← h]; ring)
    have wd : 1 - z ≠ (w254743 u : ℂ) := fun h => w084346 (by rw [← h]; ring)
    have R := w577828 hu0 hu1 w247127 w187560 w354588 w821038 w127315 wd
    have e := w823674 ht (1 - z)
    rw [sub_sub_cancel, ← hu] at e
    rw [w520112, w520112, w520112,
      ← ENNReal.ofReal_add (w997828 _ _ _) (w997828 _ _ _),
      ← ENNReal.ofReal_add (add_nonneg (w997828 _ _ _) (w997828 _ _ _))
        (w997828 _ _ _),
      ← ENNReal.ofReal_mul (by positivity), e, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    have n1 : 0 < ‖1 - z - w975969‖ := norm_pos_iff.2 (sub_ne_zero.2 w247127)
    have w570428 : 0 < ‖1 - z - w596715‖ := norm_pos_iff.2 (sub_ne_zero.2 w187560)
    have w173738 : 0 < ‖1 - z - w966900 u‖ := norm_pos_iff.2 (sub_ne_zero.2 w354588)
    have nb : 0 < ‖1 - z - w592594 u‖ := norm_pos_iff.2 (sub_ne_zero.2 w821038)
    have w597550 : 0 < ‖1 - z - (w588080 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 w127315)
    have nd : 0 < ‖1 - z - (w254743 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 wd)
    have w147913 : ‖(t : ℂ) + 1‖ = (t : ℝ) + 1 := by
      rw [show (t : ℂ) + 1 = ((t + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    have hpz : ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ =
        (t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖ := by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, norm_mul, norm_div,
        Complex.norm_natCast]
      rw [norm_sub_rev z 1]; push_cast; ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [← ENNReal.ofReal_div_of_pos (by
      simp only [norm_mul, norm_pow, w147913, h4]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by norm_num)) (mul_pos n1 w570428))
        (mul_pos w173738 nb)) (mul_pos w597550 nd))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpz]
    simp only [norm_mul, norm_pow, w147913, h4]
    have hT : ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith
    calc ((t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖) ^ 2 / (((t : ℝ) + 1) ^ 2 * 4 *
          (‖1 - z - w975969‖ * ‖1 - z - w596715‖) *
          (‖1 - z - w966900 u‖ * ‖1 - z - w592594 u‖) *
          (‖1 - z - (w588080 u : ℂ)‖ * ‖1 - z - (w254743 u : ℂ)‖))
        = ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) *
          (‖1 - z‖ ^ 2 / (4 * ((‖1 - z - w975969‖ * ‖1 - z - w596715‖) *
          (‖1 - z - w966900 u‖ * ‖1 - z - w592594 u‖) *
          (‖1 - z - (w588080 u : ℂ)‖ * ‖1 - z - (w254743 u : ℂ)‖)))) := by
          field_simp
      _ ≤ 1 * (1 / ((n : ℝ) + 1) ^ 2) *
          (18432 * (w151557 u (w966900 u) (1 - z) +
            w151557 u (w592594 u) (1 - z) +
            w151557 u (w588080 u) (1 - z))) := by
          gcongr
      _ = 18432 / ((n : ℝ) + 1) ^ 2 * (w151557 u (w966900 u) (1 - z) +
            w151557 u (w592594 u) (1 - z) +
            w151557 u (w588080 u) (1 - z)) := by ring
  have hmeas : ∀ x : ℂ, Measurable fun z : ℂ =>
      ∑ j, w149982 (z - (1 - ![x, w975969, w596715, (w254743 u : ℂ)] j)) :=
    fun x => Finset.measurable_sum _ fun j _ => w670689.comp (measurable_id.sub_const _)
  unfold v296260
  calc 4 * ∫⁻ z, ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 /
        ‖(v220501 (t : ℂ)).eval z‖ₑ
      ≤ 4 * ∫⁻ z, ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, w149982 (z - (1 - ![w966900 u, w975969, w596715,
            (w254743 u : ℂ)] j)) +
         ∑ j, w149982 (z - (1 - ![w592594 u, w975969, w596715,
            (w254743 u : ℂ)] j)) +
         ∑ j, w149982 (z - (1 - ![(w588080 u : ℂ), w975969, w596715,
            (w254743 u : ℂ)] j))) := by
        gcongr 4 * ?_
        exact lintegral_mono_ae key
    _ = ENNReal.ofReal (4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 *
          κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hmeas _),
          lintegral_add_right _ (hmeas _), w466081, w466081, w466081, hκ,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 * κ =
          884736 * κ / ((n : ℝ) + 1) ^ 2 by ring,
          div_le_one (by positivity)]
        nlinarith
    _ = 1 := ENNReal.ofReal_one

end w439130.w705092.w113691
