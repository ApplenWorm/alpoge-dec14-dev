module
public import P.M22568

public section

namespace w387988

open MeasureTheory

private lemma w682030 (W : WeierstrassCurve ℝ) (x : ℝ) :
    w526547 W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [w526547, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma w026913 (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_cases h4 : W.c₄ = 0
  · have w911673 : W.c₆ ≠ 0 := by
      intro w911673
      apply hΔ
      have h := W.c_relation
      rw [h4, w911673] at h
      linarith
    exact lt_max_of_lt_right (by positivity)
  · exact lt_max_of_lt_left (by positivity)

private lemma w382728 (W : WeierstrassCurve ℝ) {s x : ℝ} (hs : 0 < s)
    (h4 : |W.c₄| ≤ s ^ 4) (w911673 : |W.c₆| ≤ s ^ 6)
    (hx : x ∈ Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12)) :
    0 < w526547 W x ∧ w526547 W x ≤ 36 * s ^ 6 := by
  rw [w682030]
  set X := x + W.b₂ / 12 with hX
  have hX1 : s ^ 2 ≤ X := by linarith [hx.1]
  have hX2 : X ≤ 2 * s ^ 2 := by linarith [hx.2]
  have w344415 : 0 < s ^ 2 := by positivity
  have w966046 : 0 < X := lt_of_lt_of_le w344415 hX1
  have w148024 : |W.c₄ * X| ≤ s ^ 4 * (2 * s ^ 2) := by
    rw [abs_mul, abs_of_pos w966046]
    exact mul_le_mul h4 hX2 w966046.le (by positivity)
  have w052456 := abs_le.1 w148024
  have w427025 := abs_le.1 w911673
  have w268368 : (s ^ 2) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ w344415.le hX1 3
  have w092588 : X ^ 3 ≤ (2 * s ^ 2) ^ 3 := pow_le_pow_left₀ w966046.le hX2 3
  have w940935 : 0 < s ^ 6 := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem w218366 : w474982 := by
  intro hInt W hΔ
  set M := max (|W.c₄| ^ 3) (W.c₆ ^ 2) with hM
  have w931902 : 0 < M := w026913 W hΔ
  set s := M ^ (1 / 12 : ℝ) with w039754
  have hs : 0 < s := Real.rpow_pos_of_pos w931902 _
  have w447202 : s ^ 12 = M := by
    rw [w039754, ← Real.rpow_natCast, ← Real.rpow_mul w931902.le]
    norm_num
  have hneg : M ^ (-(1 / 12 : ℝ)) = s⁻¹ := Real.rpow_neg w931902.le _
  have h4 : |W.c₄| ≤ s ^ 4 := by
    have h : |W.c₄| ^ 3 ≤ (s ^ 4) ^ 3 := by
      rw [← pow_mul, w447202]
      exact le_max_left _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  have w911673 : |W.c₆| ≤ s ^ 6 := by
    have h : |W.c₆| ^ 2 ≤ (s ^ 6) ^ 2 := by
      rw [← pow_mul, w447202, sq_abs]
      exact le_max_right _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  set I := Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12) with hI
  have hIS : I ⊆ {x : ℝ | 0 < w526547 W x} := fun x hx =>
    (w382728 W hs h4 w911673 hx).1
  have hfI : ∀ x ∈ I, (6 * s ^ 3)⁻¹ ≤ (√(w526547 W x))⁻¹ := by
    intro x hx
    obtain ⟨hpos, hle⟩ := w382728 W hs h4 w911673 hx
    apply inv_anti₀ (Real.sqrt_pos.2 hpos)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hvol : volume.real I = s ^ 2 := by
    rw [hI, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have w800715 : (6 * s ^ 3)⁻¹ * s ^ 2 ≤ ∫ x in I, (√(w526547 W x))⁻¹ := by
    rw [← hvol]
    exact setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [hI]) hfI
      ((hInt W hΔ).mono_set hIS)
  have hmono : ∫ x in I, (√(w526547 W x))⁻¹ ≤
      ∫ x in {x : ℝ | 0 < w526547 W x}, (√(w526547 W x))⁻¹ :=
    setIntegral_mono_set (hInt W hΔ)
      (Filter.Eventually.of_forall fun x => inv_nonneg.2 (Real.sqrt_nonneg _))
      (Filter.Eventually.of_forall hIS)
  rw [w822358, hneg]
  have w036682 : 1 / 3 * s⁻¹ = 2 * ((6 * s ^ 3)⁻¹ * s ^ 2) := by
    field_simp
    ring
  rw [w036682]
  linarith

end w387988
