module
public import P.M74365

@[expose] public section

namespace w387988.w304991

open MeasureTheory Set

private lemma w645612 (σ : ℤ) (X : ℝ) : MeasurableSet (w844503 σ X) := by
  have hc : Continuous fun p : ℝ × ℝ => (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) := by fun_prop
  exact (measurableSet_lt measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const)

private lemma w700625 (σ : ℤ) {X : ℝ} (hX : 0 < X) :
    volume (w844503 σ X) = ENNReal.ofReal (X ^ ((5 : ℝ) / 6)) * volume (w844503 σ 1) := by
  set u := X ^ ((1 : ℝ) / 3) with hu
  set v := X ^ ((1 : ℝ) / 2) with w573381
  have hu0 : 0 < u := Real.rpow_pos_of_pos hX _
  have w961853 : 0 < v := Real.rpow_pos_of_pos hX _
  have hu3 : u ^ 3 = X := by rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
  have w291978 : v ^ 2 = X := by rw [w573381, ← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap (u⁻¹ • LinearMap.id) (v⁻¹ • LinearMap.id)
  have w557112 : LinearMap.det T = u⁻¹ * v⁻¹ := by
    simp [T, LinearMap.det_prodMap]
  have hpre : T ⁻¹' w844503 σ 1 = w844503 σ X := by
    ext ⟨a, b⟩
    simp only [T, mem_preimage, w844503, mem_ofPred_eq, LinearMap.prodMap_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have h : 4 * (u⁻¹ * a) ^ 3 + 27 * (v⁻¹ * b) ^ 2 = (4 * a ^ 3 + 27 * b ^ 2) / X := by
      rw [mul_pow, mul_pow, inv_pow, inv_pow, hu3, w291978]; ring
    rw [h, mul_div_assoc', div_pos_iff_of_pos_right hX, div_le_one hX]
  have w269974 : |(u⁻¹ * v⁻¹)⁻¹| = X ^ ((5 : ℝ) / 6) := by
    rw [abs_of_pos (inv_pos.2 (mul_pos (inv_pos.2 hu0) (inv_pos.2 w961853))), mul_inv, inv_inv,
      inv_inv, hu, w573381, ← Real.rpow_add hX]
    norm_num
  have w090100 : LinearMap.det T ≠ 0 := by
    rw [w557112]; exact mul_ne_zero (inv_ne_zero hu0.ne') (inv_ne_zero w961853.ne')
  rw [← hpre, Measure.addHaar_preimage_linearMap _ w090100, w557112, w269974]

private lemma w532842 (L : ℝ) :
    volume {b : ℝ | L ≤ 27 * b ^ 2 ∧ 27 * b ^ 2 ≤ L + 1} ≤
      ENNReal.ofReal (2 * (√((L + 1) / 27) - √(L / 27))) := by
  set α := √(L / 27)
  set β := √((L + 1) / 27)
  have hαβ : α ≤ β := Real.sqrt_le_sqrt (by linarith)
  have hsub : {b : ℝ | L ≤ 27 * b ^ 2 ∧ 27 * b ^ 2 ≤ L + 1} ⊆ Icc (-β) (-α) ∪ Icc α β := by
    rintro b ⟨h1, h2⟩
    have hlo : α ≤ |b| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hhi : |b| ≤ β := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb] at hlo hhi; exact Or.inr ⟨hlo, hhi⟩
    · rw [abs_of_nonpos hb] at hlo hhi; exact Or.inl ⟨by linarith, by linarith⟩
  calc volume _ ≤ volume (Icc (-β) (-α) ∪ Icc α β) := measure_mono hsub
    _ ≤ volume (Icc (-β) (-α)) + volume (Icc α β) := measure_union_le _ _
    _ = ENNReal.ofReal (2 * (β - α)) := by
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring

private lemma w219281 (L : ℝ) : √((L + 1) / 27) - √(L / 27) ≤ 1 / 5 := by
  have hα := Real.sqrt_nonneg (L / 27)
  have hαβ : √(L / 27) ≤ √((L + 1) / 27) := Real.sqrt_le_sqrt (by linarith)
  have hsq : √((L + 1) / 27) ^ 2 ≤ √(L / 27) ^ 2 + 1 / 27 := by
    rcases le_total 0 L with hL | hL
    · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; linarith
    · rw [Real.sqrt_eq_zero'.mpr (by linarith : L / 27 ≤ 0)]
      rcases le_total 0 (L + 1) with h1 | h1
      · rw [Real.sq_sqrt (by linarith)]; linarith
      · rw [Real.sqrt_eq_zero'.mpr (by linarith : (L + 1) / 27 ≤ 0)]; norm_num
  nlinarith

private lemma w024331 {x L : ℝ} (hx : 1 < x) (hL : 3 * x ^ 3 ≤ L) :
    2 * (√((L + 1) / 27) - √(L / 27)) ≤ x ^ (-(3 / 2 : ℝ)) / 9 := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le, ← one_div, div_div, le_div_iff₀ (by positivity)]
  set y := x ^ (3 / 2 : ℝ) with w964859
  have hy2 : y ^ 2 = x ^ 3 := by
    rw [w964859, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hx3 : 0 < x ^ 3 := by positivity
  set α := √(L / 27)
  set β := √((L + 1) / 27)
  have w611531 : α ^ 2 = L / 27 := Real.sq_sqrt (by linarith)
  have w508098 : β ^ 2 = (L + 1) / 27 := Real.sq_sqrt (by linarith)
  have hαβ : α ≤ β := Real.sqrt_le_sqrt (by linarith)
  have w225169 : y / 3 ≤ α :=
    calc y / 3 = √((y / 3) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ α := Real.sqrt_le_sqrt (by nlinarith)
  have w728137 : (β - α) * (β + α) = 1 / 27 := by
    rw [show (β - α) * (β + α) = β ^ 2 - α ^ 2 by ring, w611531, w508098]; ring
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * y / 3 ≤ β + α) (sub_nonneg.2 hαβ)]

private noncomputable def w906817 (a : ℝ) : ENNReal :=
  (Icc (-1) (2 / 3)).indicator (fun _ => ENNReal.ofReal (2 / 5)) a +
    (Ioi 1).indicator (fun x => ENNReal.ofReal (x ^ (-(3 / 2 : ℝ)) / 9)) (-a)

private lemma w420233 {a L : ℝ} (h1 : -4 * a ^ 3 - 1 ≤ L)
    (h2 : L ≤ -4 * a ^ 3) :
    volume {b : ℝ | L ≤ 27 * b ^ 2 ∧ 27 * b ^ 2 ≤ L + 1} ≤ w906817 a := by
  rcases lt_or_ge (2 / 3) a with ha | ha
  · have w570746 : (8 / 27 : ℝ) < a ^ 3 := by
      have := pow_lt_pow_left₀ ha (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
      norm_num at this; linarith
    have hempty : {b : ℝ | L ≤ 27 * b ^ 2 ∧ 27 * b ^ 2 ≤ L + 1} = ∅ := by
      ext b
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; nlinarith [sq_nonneg b]
    rw [hempty, measure_empty]; exact bot_le
  rcases le_or_gt (-1) a with ha' | ha'
  · refine (w532842 L).trans ((ENNReal.ofReal_le_ofReal (q := 2 / 5) ?_).trans ?_)
    · linarith [w219281 L]
    · rw [w906817, indicator_of_mem (mem_Icc.2 ⟨ha', ha⟩)]; exact le_self_add
  · have hx : 1 < -a := by linarith
    have hL : 3 * (-a) ^ 3 ≤ L := by nlinarith [one_lt_pow₀ hx (by norm_num : (3 : ℕ) ≠ 0)]
    refine (w532842 L).trans
      ((ENNReal.ofReal_le_ofReal (w024331 hx hL)).trans ?_)
    rw [w906817, indicator_of_mem (mem_Ioi.2 hx)]; exact le_add_self

private lemma w780397 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) :
    ∃ L, -4 * a ^ 3 - 1 ≤ L ∧ L ≤ -4 * a ^ 3 ∧
      Prod.mk a ⁻¹' w844503 σ 1 ⊆ {b : ℝ | L ≤ 27 * b ^ 2 ∧ 27 * b ^ 2 ≤ L + 1} := by
  rcases hσ with rfl | rfl
  · refine ⟨-4 * a ^ 3, by linarith, le_rfl, fun b hb => ?_⟩
    simp only [mem_preimage, w844503, mem_ofPred_eq, Int.cast_one, one_mul] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  · refine ⟨-4 * a ^ 3 - 1, le_rfl, by linarith, fun b hb => ?_⟩
    simp only [mem_preimage, w844503, mem_ofPred_eq, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]

private lemma w312590 :
    ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-(3 / 2 : ℝ)) / 9) = ENNReal.ofReal (2 / 9) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ)) / 9) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).div_const 9
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun x : ℝ => x ^ (-(3 / 2 : ℝ)) / 9 :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 1 < x) =>
      div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
    integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

private lemma w586688 : ∫⁻ a, w906817 a = ENNReal.ofReal (8 / 9) := by
  have hmeas : Measurable fun a : ℝ =>
      (Icc (-1 : ℝ) (2 / 3)).indicator (fun _ => ENNReal.ofReal (2 / 5)) a :=
    measurable_const.indicator measurableSet_Icc
  simp only [w906817]
  rw [lintegral_add_left hmeas, lintegral_indicator_const measurableSet_Icc,
    lintegral_neg_eq_self
      ((Ioi (1 : ℝ)).indicator fun x => ENNReal.ofReal (x ^ (-(3 / 2 : ℝ)) / 9)),
    lintegral_indicator measurableSet_Ioi, w312590, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma w475731 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    volume (w844503 σ 1) ≤ ENNReal.ofReal (8 / 9) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (w645612 σ 1)]
  calc ∫⁻ a, volume (Prod.mk a ⁻¹' w844503 σ 1) ≤ ∫⁻ a, w906817 a := by
        refine lintegral_mono fun a => ?_
        obtain ⟨L, h1, h2, hsub⟩ := w780397 hσ a
        exact (measure_mono hsub).trans (w420233 h1 h2)
    _ = ENNReal.ofReal (8 / 9) := w586688

private lemma w189592 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < volume (w844503 σ 1) := by
  obtain ⟨a₀, a₁, b₁, hab, hb, hsub⟩ : ∃ a₀ a₁ b₁ : ℝ, a₀ < a₁ ∧ 0 < b₁ ∧
      Ioo a₀ a₁ ×ˢ Ioo 0 b₁ ⊆ w844503 σ 1 := by
    rcases hσ with rfl | rfl
    · refine ⟨0, 1 / 4, 1 / 10, by norm_num, by norm_num, ?_⟩
      rintro ⟨a, b⟩ ⟨⟨ha0, w350689⟩, w055743, hb1⟩
      simp only [w844503, mem_ofPred_eq, Int.cast_one, one_mul]
      have h3 := pow_lt_pow_left₀ w350689 ha0.le (by norm_num : (3 : ℕ) ≠ 0)
      have h2 := pow_lt_pow_left₀ hb1 w055743.le (by norm_num : (2 : ℕ) ≠ 0)
      constructor <;> nlinarith [pow_pos ha0 3, pow_pos w055743 2]
    · refine ⟨-1 / 2, -1 / 3, 1 / 100, by norm_num, by norm_num, ?_⟩
      rintro ⟨a, b⟩ ⟨⟨ha0, w350689⟩, w055743, hb1⟩
      simp only [w844503, mem_ofPred_eq, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      have hlo := pow_lt_pow_left₀ (by linarith : (1 / 3 : ℝ) < -a) (by norm_num)
        (by norm_num : (3 : ℕ) ≠ 0)
      have hhi := pow_lt_pow_left₀ (by linarith : -a < 1 / 2) (by linarith)
        (by norm_num : (3 : ℕ) ≠ 0)
      have h2 := pow_lt_pow_left₀ hb1 w055743.le (by norm_num : (2 : ℕ) ≠ 0)
      constructor <;> nlinarith [pow_pos w055743 2]
  have w046396 : 0 < volume (Ioo a₀ a₁ ×ˢ Ioo (0 : ℝ) b₁) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
      (ENNReal.ofReal_pos.2 (by linarith)).ne'
  exact w046396.trans_le (measure_mono hsub)

theorem w669915 : w836406 := by
  intro σ hσ
  have hle := w475731 hσ
  have hfin : volume (w844503 σ 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨hfin, ENNReal.toReal_pos (w189592 hσ).ne' hfin, ?_, fun X hX => ?_⟩
  · exact (ENNReal.toReal_le_of_le_ofReal (by norm_num) hle).trans (by norm_num)
  · rw [w700625 σ hX, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hX _).le, w521684, mul_comm]

end w387988.w304991
