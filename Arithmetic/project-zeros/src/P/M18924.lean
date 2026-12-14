module

public import P.M29208
public import P.M64448
public import P.M84919

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology NumberField


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem w008665 {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => b / Real.log x) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul b
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos hb (Real.log_pos hx)

theorem w924064 : w812585 (w844987 L) := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := w225785 L
  obtain ⟨C, hC, w186227⟩ := w748093
  set n : ℝ := (Module.finrank ℚ L : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Module.finrank_pos
  set K₀ := max K 0 with hK₀
  set M := rexp (3 * n + 2 * K₀) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have w646646 : 0 < M := by positivity
  set a := 1 / (M * rexp 1 * C * A) with ha
  have ha0 : 0 < a := by positivity
  set B := C / a + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, 1, one_pos, ?_⟩
  have t1 := w008665 ha0
  have t2 := w008665 (mul_pos w646646 ha0)
  have w823203 := w008665 (by positivity : (0 : ℝ) < 1 / A)
  filter_upwards [t1.eventually hK, t2.eventually hK, t1.eventually w186227, w823203.eventually w186227,
    eventually_gt_atTop 1] with x h1 h2 h3 h4 hx
  have w246520 : 0 < Real.log x := Real.log_pos hx
  set ε := a / Real.log x with hε
  have hε0 : 0 < ε := div_pos ha0 w246520
  have w172710 : M * a / Real.log x = M * ε := by rw [hε, mul_div_assoc]
  have hη : 1 / A / Real.log x = 1 / (A * Real.log x) := by rw [div_div]
  rw [w172710] at h2
  rw [hη] at h4
  set φ₁ := ∑' m, w863871 L ε m
  set φ₂ := ∑' m, w863871 L (M * ε) m
  have w260099 : Real.log (1 / (M * ε)) = Real.log (1 / ε) - Real.log M := by
    rw [show 1 / (M * ε) = (1 / ε) / M by field_simp, Real.log_div (by positivity) w646646.ne']
  have hdiff : 3 ≤ φ₁ - φ₂ := by
    have w104236 : Real.log M = 3 * n + 2 * K₀ := Real.log_exp _
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).2
    rw [w260099, w104236] at a2
    have w854993 : K ≤ K₀ := le_max_left _ _
    have : 3 * n ≤ n * (φ₁ - φ₂) := by nlinarith
    nlinarith
  have hs1 := w775462 L hε0
  have w344415 := w775462 L (mul_pos w646646 hε0)
  have w054873 : ∀ m ∉ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, w004871 L x A B m = 0 := fun m hm => by
    simp [w004871, hm]
  have w221939 : Summable (w004871 L x A B) := summable_of_ne_finset_zero w054873
  have hsa := (w677395 (by positivity : (0 : ℝ) < 1 / (A * Real.log x))).mul_left
    (M * ε * rexp 1)
  have w718680 := (w677395 hε0).mul_left (1 / (B * Real.log x))
  have hsum : φ₁ - φ₂ ≤ M * ε * rexp 1 * ∑' m, w133463 (1 / (A * Real.log x)) m +
      ∑' m, w004871 L x A B m + 1 / (B * Real.log x) * ∑' m, w133463 ε m := by
    rw [← Summable.tsum_sub hs1 w344415, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add hsa w221939, ← Summable.tsum_add (hsa.add w221939) w718680]
    exact Summable.tsum_le_tsum (fun m => w633034 L hx hA hB0 hε0 hM1 m)
      (hs1.sub w344415) ((hsa.add w221939).add w718680)
  have w800715 : M * ε * rexp 1 * ∑' m, w133463 (1 / (A * Real.log x)) m ≤ 1 := by
    calc M * ε * rexp 1 * ∑' m, w133463 (1 / (A * Real.log x)) m
        ≤ M * ε * rexp 1 * (C / (1 / (A * Real.log x))) := by gcongr
      _ = 1 := by
        rw [hε, ha]
        field_simp
  have w539582 : 1 / (B * Real.log x) * ∑' m, w133463 ε m ≤ 1 := by
    calc 1 / (B * Real.log x) * ∑' m, w133463 ε m ≤ 1 / (B * Real.log x) * (C / ε) := by
          gcongr
      _ = C / (a * B) := by
          rw [hε]
          field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity), hB, mul_add, mul_div_cancel₀ _ ha0.ne']
          linarith
  have hmid : ∑' m, w004871 L x A B m =
      ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ w844987 L, (1 : ℝ) / q := by
    rw [tsum_eq_sum w054873, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => by simp [w004871, hm]
  rw [← hmid]
  linarith

open scoped Classical in
theorem w284304 {A : ℝ} (hA : 0 < A) :
    ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ Y : ℝ, x ^ A ≤ Y ∧ Y ≤ x ^ B ∧
      c * Y ≤ ∑ p ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with p ∈ w844987 L, Real.log p := by
  obtain ⟨B', c', hc', w000881⟩ := w924064 L A hA
  set D := max (B' - A) 0 / Real.log 2 with hD
  have hD0 : 0 ≤ D := div_nonneg (le_max_right _ _) (Real.log_nonneg one_le_two)
  refine ⟨B', A * c' / (D + 1), by positivity, ?_⟩
  filter_upwards [w000881, eventually_ge_atTop (rexp 1)] with x hx hxe
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hxe
  have w246520 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hx0 : 1 ≤ x ^ A := Real.one_le_rpow hx1.le hA.le
  have w493827 : x ^ A ≤ x ^ B' := by
    obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (by linarith : (∑ q ∈ Finset.Icc ⌈x ^ A⌉₊
      ⌊x ^ B'⌋₊ with q ∈ w844987 L, (1 : ℝ) / q) ≠ 0)
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    calc x ^ A ≤ q := Nat.ceil_le.mp hq.1.1
      _ ≤ x ^ B' := (Nat.le_floor_iff (by positivity)).mp hq.1.2
  obtain ⟨j, w138800, w606438, w798704⟩ := w956089 (w844987 L) hx0 w493827 hx
  set J := ⌊Real.logb 2 (x ^ B' / x ^ A)⌋₊ with w513829
  set Y := (2 : ℝ) ^ j * x ^ A with hY
  have w359842 : x ^ A ≤ Y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have w722820 : 1 ≤ Y := hx0.trans w359842
  refine ⟨Y, w359842, w606438, ?_⟩
  have w146394 : A * Real.log x ≤ Real.log Y := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) w359842
  have w815212 : (J : ℝ) + 1 ≤ (D + 1) * Real.log x := by
    have w657298 : Real.logb 2 (x ^ B' / x ^ A) = (B' - A) * Real.log x / Real.log 2 := by
      rw [Real.logb, Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
      ring
    have h1 : (J : ℝ) ≤ D * Real.log x := by
      calc (J : ℝ) ≤ Real.logb 2 (x ^ B' / x ^ A) :=
            Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr w493827))
        _ = (B' - A) * Real.log x / Real.log 2 := w657298
        _ ≤ max (B' - A) 0 * Real.log x / Real.log 2 := by
            gcongr
            exact le_max_left _ _
        _ = D * Real.log x := by
            rw [hD]
            ring
    nlinarith
  have w632629 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  calc A * c' / (D + 1) * Y = Y * (A * Real.log x) * (c' / ((D + 1) * Real.log x)) := by
        field_simp
    _ ≤ Y * Real.log Y * (c' / ((J : ℝ) + 1)) := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg w722820)
    _ ≤ Y * Real.log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ w844987 L, (1 : ℝ) / q := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg w722820)
    _ ≤ _ := w803766 (w844987 L) w722820

end w883580
