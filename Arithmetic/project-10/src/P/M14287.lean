module
public import P.M22064

public section

namespace w387988.w007212

open w387988.w304991 MeasureTheory Set

private noncomputable def w608509 (X u : ℝ) : ℝ := 2 * (√(u + X / 27) - √u)

private lemma w139282 {S : Set ℝ} {r : ℝ} (h₁ : Ioo (-r) r ⊆ S)
    (h₂ : S ⊆ Icc (-r) r) : volume S = ENNReal.ofReal (2 * r) := by
  refine le_antisymm ((measure_mono h₂).trans_eq ?_) ((le_of_eq ?_).trans (measure_mono h₁))
  · rw [Real.volume_Icc]; congr 1; ring
  · rw [Real.volume_Ioo]; congr 1; ring

private lemma w459609 (v : ℝ) : volume {b : ℝ | b ^ 2 ≤ v} = ENNReal.ofReal (2 * √v) :=
  w139282 (fun _ hb => (Real.sq_lt.mpr hb).le)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt hb))

private lemma w244748 (v : ℝ) : volume {b : ℝ | b ^ 2 < v} = ENNReal.ofReal (2 * √v) :=
  w139282 (fun _ hb => Real.sq_lt.mpr hb)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt (le_of_lt hb)))

private lemma w261333 (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have w181343 : {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = {b | b ^ 2 ≤ u + c} \ {b | b ^ 2 ≤ u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_le.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨lt_of_not_ge h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 ≤ u} ⊆ {b | b ^ 2 ≤ u + c} := fun b (hb : b ^ 2 ≤ u) =>
    show b ^ 2 ≤ u + c by linarith
  rw [w181343, measure_sdiff hsub
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [w459609]; exact ENNReal.ofReal_ne_top), w459609, w459609, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma w242307 (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have w181343 : {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = {b | b ^ 2 < u + c} \ {b | b ^ 2 < u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_lt.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨le_of_not_gt h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 < u} ⊆ {b | b ^ 2 < u + c} := fun b (hb : b ^ 2 < u) =>
    show b ^ 2 < u + c by linarith
  rw [w181343, measure_sdiff hsub
    (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [w244748]; exact ENNReal.ofReal_ne_top), w244748, w244748, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma w080472 {X : ℝ} (hX : 0 ≤ X) (u : ℝ) : 0 ≤ w608509 X u := by
  have := Real.sqrt_le_sqrt (show u ≤ u + X / 27 by linarith)
  unfold w608509
  linarith

private lemma w948335 {X : ℝ} (hX : 0 ≤ X) (u : ℝ) :
    w608509 X u ≤ 2 * √(X / 27) := by
  unfold w608509
  rcases le_total u 0 with hu | hu
  · have := Real.sqrt_le_sqrt (show u + X / 27 ≤ X / 27 by linarith)
    rw [Real.sqrt_eq_zero'.mpr hu]
    linarith
  · have h₁ := Real.sq_sqrt hu
    have h₂ := Real.sq_sqrt (show 0 ≤ X / 27 by positivity)
    have h₃ := mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg (X / 27))
    have h₄ : √(u + X / 27) ≤ √((√u + √(X / 27)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at h₄
    linarith

private lemma w657700 (X : ℝ) : MonotoneOn (w608509 X) (Iic 0) := by
  intro u (hu : u ≤ 0) v (w573381 : v ≤ 0) huv
  simp only [w608509, Real.sqrt_eq_zero'.mpr hu, Real.sqrt_eq_zero'.mpr w573381]
  gcongr

private lemma w199573 {X : ℝ} (hX : 0 ≤ X) :
    AntitoneOn (w608509 X) (Ici 0) := by
  intro u (hu : 0 ≤ u) v (w573381 : 0 ≤ v) huv
  have hc : 0 ≤ X / 27 := by positivity
  have key : √(v + X / 27) * √u ≤ √(u + X / 27) * √v := by
    rw [← Real.sqrt_mul (show 0 ≤ v + X / 27 by linarith) u,
      ← Real.sqrt_mul (show 0 ≤ u + X / 27 by linarith) v]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left huv hc])
  have hsq : (√(v + X / 27) + √u) ^ 2 ≤ (√(u + X / 27) + √v) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ v + X / 27 by linarith), Real.sq_sqrt hu,
      Real.sq_sqrt (show 0 ≤ u + X / 27 by linarith), Real.sq_sqrt w573381]
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  unfold w608509
  linarith

private lemma w483442 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s : ℝ, s ≤ 0 ∧ w304640 σ X = fun a => w608509 X ((s - 4 * a ^ 3) / 27) := by
  rcases hσ with rfl | rfl
  · refine ⟨0, le_rfl, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ w844503 1 X} =
        {b | (0 - 4 * a ^ 3) / 27 < b ^ 2 ∧ b ^ 2 ≤ (0 - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [w844503, Int.cast_one, one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [w304640, this, w261333 _ _ (by positivity), ← w608509,
      ENNReal.toReal_ofReal (w080472 hX _)]
  · refine ⟨-X, by linarith, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ w844503 (-1) X} =
        {b | (-X - 4 * a ^ 3) / 27 ≤ b ^ 2 ∧ b ^ 2 < (-X - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [w844503, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [w304640, this, w242307 _ _ (by positivity), ← w608509,
      ENNReal.toReal_ofReal (w080472 hX _)]

private lemma w011071 {X s : ℝ} (hX : 0 ≤ X) (hs : s ≤ 0) :
    ∃ c : ℝ, MonotoneOn (fun a => w608509 X ((s - 4 * a ^ 3) / 27)) (Iic c) ∧
      AntitoneOn (fun a => w608509 X ((s - 4 * a ^ 3) / 27)) (Ici c) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 4 * c ^ 3 = s := ⟨-(-s / 4) ^ (((3 : ℕ) : ℝ)⁻¹), by
    rw [neg_pow, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]; ring⟩
  have hodd : Odd 3 := ⟨1, by norm_num⟩
  refine ⟨c, fun a (ha : a ≤ c) b (hb : b ≤ c) hab => ?_, fun a (ha : c ≤ a) b _ hab => ?_⟩
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr hb
    exact w199573 hX (show (0 : ℝ) ≤ (s - 4 * b ^ 3) / 27 by linarith)
      (show (0 : ℝ) ≤ (s - 4 * a ^ 3) / 27 by linarith) (by linarith)
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr ha
    exact w657700 X (show (s - 4 * b ^ 3) / 27 ≤ 0 by linarith)
      (show (s - 4 * a ^ 3) / 27 ≤ 0 by linarith) (by linarith)

theorem w604247 : w178412 := by
  intro σ hσ V hV
  obtain ⟨s, hs, w908846⟩ := w483442 hσ hV
  have w432456 : 2 * √(V / 27) ≤ V ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (show 0 ≤ V / 27 by positivity), Real.sq_sqrt hV,
      Real.sqrt_nonneg (V / 27), Real.sqrt_nonneg V]
  rw [w908846]
  exact ⟨fun a => ⟨w080472 hV _, (w948335 hV _).trans w432456⟩,
    w011071 hV hs⟩

end w387988.w007212
