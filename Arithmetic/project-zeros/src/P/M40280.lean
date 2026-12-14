module
public import P.M26065
public import P.M86618
public import P.M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w902350
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

theorem w383441 {p : ℕ} [Fact p.Prime] {n : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : v795985.w533285 p n ϖ f) {r m k : ℕ}
    (w062960 : m + k = r) :
    w183652 p n (v795985.w313887 r m k f) (v795985.w313887 r m k f) ≤ ((r : ℝ) + 1) * n * (6 * r) ^ 2 := by
  set s : Set ℝ := Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) with hs
  have hms : MeasurableSet s := measurableSet_Icc
  have hM : w357961.w080701.w099946 p s ≤ ENNReal.ofReal (1 / 3) := by
    unfold w357961.w080701.w099946
    rw [withDensity_apply _ hms]
    calc ∫⁻ x in s, ENNReal.ofReal x⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p))
        ≤ ∫⁻ _x in s, ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p)) := by
          apply setLIntegral_mono measurable_const
          intro x hx
          apply ENNReal.ofReal_le_ofReal
          rcases (NNReal.coe_nonneg ϖ).eq_or_lt with h0 | h0
          · have hx0 : x = 0 := by
              rw [hs, ← h0] at hx
              linarith [hx.1, hx.2]
            rw [hx0, ← h0]
            simp
          · exact inv_anti₀ (by positivity) hx.1
      _ = ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ * (volume.restrict (Set.Ico (1 : ℝ) p)) s := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ * volume s := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (1 / 3) := by
          rw [hs, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rcases (NNReal.coe_nonneg ϖ).eq_or_lt with h0 | h0
          · rw [← h0]
            norm_num
          · have e : (3 * (ϖ : ℝ))⁻¹ * (4 * ϖ - 3 * ϖ) = 1 / 3 := by
              field_simp
              ring
            rw [e]
  have hfin : w357961.w080701.w099946 p s < ⊤ := lt_of_le_of_lt hM ENNReal.ofReal_lt_top
  have w688553 : (w357961.w080701.w099946 p s).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (hM.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  have w107972 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      ((w883580.v036057 p (v795985.w313887 r m k f i j) μ : ℝ≥0) : ℝ) * (w883580.v036057 p (v795985.w313887 r m k f i j) μ : ℝ≥0) ≤
        s.indicator (fun _ => (6 * (r : ℝ)) ^ 2) μ := by
    intro i j μ
    have h1 : w883580.v036057 p (v795985.w313887 r m k f i j) μ ≤ v795985.w313887 r m k f i j μ := Set.indicator_le_self _ _ μ
    have h0 : (0 : ℝ) ≤ (w883580.v036057 p (v795985.w313887 r m k f i j) μ : ℝ≥0) := NNReal.coe_nonneg _
    by_cases hμ : μ ∈ s
    · rw [Set.indicator_of_mem hμ]
      have h2 : v795985.w313887 r m k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
        simp only [v795985.w313887]
        split_ifs
        · exact Nat.cast_le.mpr (by omega)
        · exact zero_le
      have h3 : ((w883580.v036057 p (v795985.w313887 r m k f i j) μ : ℝ≥0) : ℝ) ≤ 6 * r := by
        have h4 := h1.trans h2
        exact_mod_cast h4
      nlinarith
    · rw [Set.indicator_of_notMem hμ]
      have h2 : v795985.w313887 r m k f i j μ = 0 := by
        simp only [v795985.w313887]
        rw [if_neg]
        intro hij
        exact hμ (by
          by_contra h
          have := hf.w695988 μ h
          omega)
      have h5 : w883580.v036057 p (v795985.w313887 r m k f i j) μ = 0 := le_antisymm (h2 ▸ h1) zero_le
      rw [h5]
      simp
  have w589142 : ∀ (i : Fin (m + 1)) (j : ℕ),
      w357961.w560388.w025060 p (w883580.v036057 p (v795985.w313887 r m k f i j)) (w883580.v036057 p (v795985.w313887 r m k f i j)) ≤ (6 * (r : ℝ)) ^ 2 := by
    intro i j
    unfold w357961.w560388.w025060
    have hint : Integrable (s.indicator fun _ => (6 * (r : ℝ)) ^ 2) (w357961.w080701.w099946 p) :=
      IntegrableOn.integrable_indicator (by
        haveI : IsFiniteMeasure ((w357961.w080701.w099946 p).restrict s) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
        exact integrable_const _) hms
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) hint
      (Filter.Eventually.of_forall (w107972 i j))).trans ?_
    rw [integral_indicator_const _ hms, smul_eq_mul]
    have hr : (0 : ℝ) ≤ (6 * (r : ℝ)) ^ 2 := by positivity
    calc (w357961.w080701.w099946 p).real s * (6 * (r : ℝ)) ^ 2 ≤ 1 * (6 * (r : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right w688553 hr
      _ = (6 * (r : ℝ)) ^ 2 := one_mul _
  have hsum : w183652 p n (v795985.w313887 r m k f) (v795985.w313887 r m k f) ≤
      ∑ _i : Fin (m + 1), ∑ _j ∈ Finset.range n, (6 * (r : ℝ)) ^ 2 := by
    unfold w183652 w883580.Cone.v376252
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => w589142 i j
  refine hsum.trans ?_
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w670618 : (m : ℝ) ≤ r := by exact_mod_cast (by omega : m ≤ r)
  have w532320 : (0 : ℝ) ≤ (n : ℝ) * (6 * r) ^ 2 := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) + 1 ≤ r + 1) w532320]

end w920300.v359527.w902350
