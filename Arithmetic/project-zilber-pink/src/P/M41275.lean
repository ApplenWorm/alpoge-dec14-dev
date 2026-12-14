module
public import P.M38359
public import P.M22506

@[expose] public section

noncomputable section
namespace w883580.v088177

open w883580.w825613 MeasureTheory Set
open scoped ENNReal

theorem w511882 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) (B j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) :
    1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ 1 - 4 * B * μ / m - 4 * j * w296632 B := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  have h1 : 4 * B * μ / m ≤ 2 * u := by
    rw [div_le_iff₀ hm]; linarith
  have h2 : 4 * j * w296632 B ≤ 4 * ((j : ℝ) * μ) / (m * u) := by
    unfold w296632
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu2.le hj0]
  linarith

theorem w453397 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 2 ≤ B) (j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m))
    (ha : 0 < 1 + 8 * w296632 B - 4 * B * μ / m - 4 * w296632 B * (j + 5)) :
    1 + 8 * w296632 B - 4 * B * μ / m - 4 * w296632 B * (j + 5) ≤
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) := by
  obtain ⟨hu1, hu2⟩ := hu
  have w347809 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  set S := 4 * B * μ / m with hS
  have hSB : 4 * μ / m = S / B := by
    rw [hS]; field_simp
  have h1 : 2 * u ≤ S + S / B := by
    rw [← hSB, hS, ← add_div, le_div_iff₀ hm]; linarith
  have h2 : 4 * ((j : ℝ) * μ) / (m * u) ≤ 2 * j / B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu1.le hj0]
  have he : w296632 B * (2 * B + 2) = 1 := by
    unfold w296632; field_simp
  have he0 : 0 < w296632 B := by unfold w296632; positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have key : S / B + 2 * j / B ≤ 4 * w296632 B * j + 12 * w296632 B := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left w347809 he0.le, mul_nonneg hj0 he0.le]
  linarith

theorem w246063 (B : ℕ) : 0 < w296632 B := by
  unfold w296632; positivity

theorem w089789 (B : ℕ) : w478834 B = 1 + 8 * w296632 B := by
  unfold w478834 w296632
  field_simp
  ring

theorem w251942 (B₁ : ℕ) : (w985889 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold w985889; push_cast; ring

private theorem w251473 (B₁ : ℕ) : (0 : ℝ) < w985889 B₁ := by
  rw [w251942]; positivity

theorem w873582 {m μ c : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (hc : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ c) :
    ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), w441391 m (j * μ) u ≤
      ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), w441391 m (j * μ) u
      ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal ((max c 0) ^ 2 * u⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold w441391
        rw [← div_eq_mul_inv]
        gcongr
        exact hc u hu
    _ = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), (max c 0) ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ = ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
        rw [integral_const_mul, w952235 hm hμ hB, mul_comm]

theorem w666422 {m μ a : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (ha0 : 0 ≤ a) (ha : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      a ≤ max (1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u)) 0) :
    ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2) ≤
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), w441391 m (j * μ) u := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2)
      = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), a ^ 2 * u⁻¹) := by
        rw [integral_const_mul, w952235 hm hμ hB, mul_comm]
    _ = ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal (a ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), w441391 m (j * μ) u := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold w441391
        rw [← div_eq_mul_inv]
        gcongr
        exact ha u hu

theorem w995871 (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (max (w802698 B₁ B μ - 4 * w296632 B * (i + 1 / 2) - w296632 B) 0) ^ 2 ≤
        8 * w296632 B * v872073 (w802698 B₁ B μ) (w296632 B) (w492865 B) i ∧
      8 * w296632 B * v872073 (w802698 B₁ B μ) (w296632 B) (w492865 B) i ≤
        (max (w802698 B₁ B μ - 4 * w296632 B * i) 0) ^ 2 := by
  have w347809 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hS : 0 ≤ 4 * B * μ / w985889 B₁ := by
    have := w251473 B₁
    positivity
  have hle : w802698 B₁ B μ ≤ w478834 B := by
    unfold w802698
    exact max_le (by linarith) (by unfold w478834; positivity)
  have hτ : w478834 B ≤ 7 / 3 := by
    unfold w478834
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine w014137 hB rfl (le_max_right _ _) (hle.trans hτ) ?_ le_rfl i
  rw [div_le_iff₀ (by have := w246063 B; positivity)]
  calc w802698 B₁ B μ ≤ w478834 B := hle
    _ = ((B : ℝ) + 5) / 2 * (4 * w296632 B) := by
      unfold w478834 w296632
      field_simp
      ring

theorem w022128 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
  have h1 : 0 ≤ 1 / (B : ℝ) := by positivity
  exact Real.log_nonneg (by linarith)

theorem w712676 (B₁ B : ℕ) (μ : ℝ) (i : ℕ) :
    0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) *
      v872073 (w802698 B₁ B μ) (w296632 B) (w492865 B) i := by
  have := w246063 B
  exact mul_nonneg (mul_nonneg (w022128 B) (by positivity))
    (w808940 _ _ _ i)

theorem w423339 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i ≤ j + 1) :
    w507505 (w985889 B₁) (j * μ) μ ≤ ENNReal.ofReal (w425379 B₁ μ i) := by
  have hm := w251473 B₁
  rw [w059721 (w251942 B₁) hμ hj, w425379,
    ENNReal.ofReal_sum_of_nonneg fun B _ => w712676 B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have w347809 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  refine (w873582 hm hμ (by omega) j
    fun u hu => w511882 hm hμ B j hu).trans ?_
  have he := w246063 B
  have hij' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hij
  have hc : 1 - 4 * B * μ / w985889 B₁ - 4 * j * w296632 B ≤
      w802698 B₁ B μ - 4 * w296632 B * (i + 1 / 2) - w296632 B := by
    have h1 : w478834 B - 4 * B * μ / w985889 B₁ ≤ w802698 B₁ B μ := le_max_left _ _
    rw [w089789] at h1
    nlinarith [mul_le_mul_of_nonneg_left hij' he.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * w296632 B)]
  refine mul_le_mul_of_nonneg_left ?_ (w022128 B)
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hc le_rfl) 2).trans
    (w995871 B₁ w347809 hμ i).1

theorem w685401 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i = j + 5) :
    ENNReal.ofReal (w425379 B₁ μ i) ≤ w507505 (w985889 B₁) (j * μ) μ := by
  have hm := w251473 B₁
  rw [w059721 (w251942 B₁) hμ hj, w425379,
    ENNReal.ofReal_sum_of_nonneg fun B _ => w712676 B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have w347809 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have he := w246063 B
  refine le_trans ?_ (w666422 hm hμ (by omega) j
    (a := max (w802698 B₁ B μ - 4 * w296632 B * i) 0) (le_max_right _ _) ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * w296632 B)]
    exact mul_le_mul_of_nonneg_left (w995871 B₁ w347809 hμ i).2 (w022128 B)
  · intro u hu
    rcases le_or_gt (w802698 B₁ B μ - 4 * w296632 B * i) 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h.le]
      refine le_max_of_le_left ?_
      have w802658 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have w077928 : 0 < w802698 B₁ B μ := by nlinarith
      have hx : 0 < w478834 B - 4 * B * μ / w985889 B₁ := by
        by_contra hc
        push_neg at hc
        have : w802698 B₁ B μ = 0 := max_eq_right hc
        linarith
      have hγ : w802698 B₁ B μ = 1 + 8 * w296632 B - 4 * B * μ / w985889 B₁ := by
        rw [← w089789]; exact max_eq_left hx.le
      subst hij
      push_cast at h ⊢
      rw [hγ] at h ⊢
      have key := w453397 hm hμ w347809 j hu (by linarith)
      linarith

theorem w821174 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i) :
    w507505 (w985889 B₁) (i * μ) μ ≤ ENNReal.ofReal (w425379 B₁ μ i) :=
  w423339 hμ hi (by omega)

theorem w139117 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 6 ≤ i) :
    ENNReal.ofReal (w425379 B₁ μ i) ≤ w507505 (w985889 B₁) (((i : ℝ) - 5) * μ) μ := by
  have := w685401 (B₁ := B₁) hμ (i := i) (j := i - 5) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ i)] at this
  push_cast at this
  exact this

end w883580.v088177
