module
public import P.M74365

public section

namespace w387988.w304991

open MeasureTheory Set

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

private lemma w565574 (X : ℝ) : Continuous (w608509 X) := by
  unfold w608509
  fun_prop

private lemma w742682 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s : ℝ, s ≤ 0 ∧ ∀ a : ℝ, volume {b : ℝ | (a, b) ∈ w844503 σ X} =
      ENNReal.ofReal (w608509 X ((s - 4 * a ^ 3) / 27)) := by
  rcases hσ with rfl | rfl
  · refine ⟨0, le_rfl, fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ w844503 1 X} =
        {b | (0 - 4 * a ^ 3) / 27 < b ^ 2 ∧ b ^ 2 ≤ (0 - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [w844503, Int.cast_one, one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [this, w261333 _ _ (by positivity), w608509]
  · refine ⟨-X, by linarith, fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ w844503 (-1) X} =
        {b | (-X - 4 * a ^ 3) / 27 ≤ b ^ 2 ∧ b ^ 2 < (-X - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [w844503, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [this, w242307 _ _ (by positivity), w608509]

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

private lemma w138136 {f : ℝ → ℝ} {m x₀ : ℝ} {n : ℕ}
    (hf : MonotoneOn f (Icc x₀ (x₀ + n))) (h0 : ∀ x, 0 ≤ f x) (hm : ∀ x, f x ≤ m) :
    |∑ i ∈ Finset.range (n + 1), f (x₀ + i) - ∫ x in x₀..x₀ + n, f x| ≤ m := by
  have h₁ := hf.sum_le_integral
  have h₂ := hf.integral_le_sum
  have e₁ : ∑ i ∈ Finset.range (n + 1), f (x₀ + i) =
      ∑ i ∈ Finset.range n, f (x₀ + i) + f (x₀ + n) := Finset.sum_range_succ _ _
  have e₂ : ∑ i ∈ Finset.range (n + 1), f (x₀ + i) =
      ∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1)) + f (x₀ + ↑(0 : ℕ)) := Finset.sum_range_succ' _ _
  rw [abs_le]
  constructor <;> linarith [h0 (x₀ + ↑(0 : ℕ)), hm (x₀ + n)]

private lemma w465307 {f : ℝ → ℝ} {m x₀ : ℝ} {n : ℕ}
    (hf : AntitoneOn f (Icc x₀ (x₀ + n))) (h0 : ∀ x, 0 ≤ f x) (hm : ∀ x, f x ≤ m) :
    |∑ i ∈ Finset.range (n + 1), f (x₀ + i) - ∫ x in x₀..x₀ + n, f x| ≤ m := by
  have h₁ := hf.sum_le_integral
  have h₂ := hf.integral_le_sum
  have e₁ : ∑ i ∈ Finset.range (n + 1), f (x₀ + i) =
      ∑ i ∈ Finset.range n, f (x₀ + i) + f (x₀ + n) := Finset.sum_range_succ _ _
  have e₂ : ∑ i ∈ Finset.range (n + 1), f (x₀ + i) =
      ∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1)) + f (x₀ + ↑(0 : ℕ)) := Finset.sum_range_succ' _ _
  rw [abs_le]
  constructor <;> linarith [h0 (x₀ + n), hm (x₀ + ↑(0 : ℕ))]

private lemma w108471 (g : ℝ → ℝ) (N : ℕ) :
    ∑ A ∈ Finset.Icc (-(N : ℤ)) N, g A = ∑ i ∈ Finset.range (2 * N + 1), g (-N + i) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map,
    show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  push_cast
  rfl

private lemma w802656 {f : ℝ → ℝ} {m c : ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) (hm : ∀ x, f x ≤ m) (hmono : MonotoneOn f (Iic c))
    (hanti : AntitoneOn f (Ici c)) (x₀ : ℝ) (n : ℕ) :
    |∑ i ∈ Finset.range (n + 1), f (x₀ + i) - ∫ x in x₀..x₀ + n, f x| ≤ 3 * m := by
  have hm0 : 0 ≤ m := (h0 0).trans (hm 0)
  by_cases h₁ : x₀ + n ≤ c
  · exact (w138136 (hmono.mono fun x hx => hx.2.trans h₁) h0
      hm).trans (by linarith)
  by_cases h₂ : c ≤ x₀
  · exact (w465307 (hanti.mono fun x hx => h₂.trans hx.1) h0
      hm).trans (by linarith)
  rw [not_le] at h₁ h₂
  set j := ⌊c - x₀⌋₊ with hj
  have hjc : x₀ + j ≤ c := by have := Nat.floor_le (sub_nonneg.mpr h₂.le); linarith
  have hcj : c < x₀ + ((j + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (c - x₀); push_cast; linarith
  have hjn : j < n := (Nat.floor_lt (sub_nonneg.mpr h₂.le)).mpr (by linarith)
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - (j + 1), by omega⟩
  have hsum : ∑ i ∈ Finset.range (j + 1 + k + 1), f (x₀ + i) = ∑ i ∈ Finset.range (j + 1),
      f (x₀ + i) + ∑ i ∈ Finset.range (k + 1), f (x₀ + ((j + 1 : ℕ) : ℝ) + i) := by
    rw [show j + 1 + k + 1 = (j + 1) + (k + 1) by ring, Finset.sum_range_add]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    push_cast
    ring_nf
  have hint : ((∫ x in x₀..x₀ + j, f x) + ∫ x in x₀ + j..x₀ + ((j + 1 : ℕ) : ℝ), f x) +
      ∫ x in x₀ + ((j + 1 : ℕ) : ℝ)..x₀ + ((j + 1 : ℕ) : ℝ) + k, f x =
      ∫ x in x₀..x₀ + ((j + 1 + k : ℕ) : ℝ), f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    push_cast
    ring_nf
  have hA := w138136 (x₀ := x₀) (n := j)
    (hmono.mono fun x hx => hx.2.trans hjc) h0 hm
  have hB := w465307 (x₀ := x₀ + ((j + 1 : ℕ) : ℝ)) (n := k)
    (hanti.mono fun x hx => hcj.le.trans hx.1) h0 hm
  have hC : |∫ x in x₀ + j..x₀ + ((j + 1 : ℕ) : ℝ), f x| ≤ m := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := m)
      fun x _ => ?_).trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hm x
    · have : x₀ + ((j + 1 : ℕ) : ℝ) - (x₀ + j) = 1 := by push_cast; ring
      rw [this, abs_one, mul_one]
  rw [hsum, ← hint]
  rw [abs_le] at hA hB hC ⊢
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2]

private lemma w864695 {σ : ℤ} {X Z : ℝ} (w512847 : 0 ≤ Z) {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : ∀ a, 0 ≤ f a)
    (w114966 : ∀ a, volume {b : ℝ | (a, b) ∈ w844503 σ X} = ENNReal.ofReal (f a)) :
    (volume (w502418 σ X Z)).toReal = ∫ a in -Z ^ ((1 : ℝ) / 3)..Z ^ ((1 : ℝ) / 3), f a := by
  set W := Z ^ ((1 : ℝ) / 3) with hW
  have w547309 : 0 ≤ W := Real.rpow_nonneg w512847 _
  have w785563 : W ^ 3 = Z := by rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul w512847]; norm_num
  have hmem : ∀ a : ℝ, |a| ^ 3 ≤ Z ↔ a ∈ Icc (-W) W := fun a => by
    rw [← w785563, pow_le_pow_iff_left₀ (abs_nonneg a) w547309 (by norm_num), mem_Icc, abs_le]
  have hmeas : MeasurableSet (w502418 σ X Z) := by
    have h₁ : Measurable fun p : ℝ × ℝ => (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) := by fun_prop
    have h₂ : Measurable fun p : ℝ × ℝ => |p.1| ^ 3 := by fun_prop
    exact ((measurableSet_lt measurable_const h₁).inter
      (measurableSet_le h₁ measurable_const)).inter (measurableSet_le h₂ measurable_const)
  have w167635 : ∀ a, volume (Prod.mk a ⁻¹' w502418 σ X Z) =
      (Icc (-W) W).indicator (fun a => ENNReal.ofReal (f a)) a := fun a => by
    by_cases ha : |a| ^ 3 ≤ Z
    · rw [indicator_of_mem ((hmem a).mp ha), ← w114966]
      congr 1
      ext b
      simp [w502418, ha]
    · rw [indicator_of_notMem fun h => ha ((hmem a).mpr h)]
      have : Prod.mk a ⁻¹' w502418 σ X Z = ∅ := by
        ext b
        simp [w502418, ha]
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas, lintegral_congr w167635,
    lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    hf.integrableOn_Icc (ae_of_all _ h0), ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun a _ => h0 a),
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

theorem w778005 : w595757 := by
  intro σ hσ X Z hX w512847
  obtain ⟨s, hs, w114966⟩ := w742682 hσ (by linarith : (0 : ℝ) ≤ X)
  obtain ⟨c, hmono, hanti⟩ := w011071 (by linarith : (0 : ℝ) ≤ X) hs
  set f : ℝ → ℝ := fun a => w608509 X ((s - 4 * a ^ 3) / 27) with w059655
  have hf : Continuous f := (w565574 X).comp (by fun_prop)
  have h0 : ∀ a, 0 ≤ f a := fun a => w080472 (by linarith) _
  have hm : ∀ a, f a ≤ 2 * √(X / 27) := fun a => w948335 (by linarith) _
  have w908846 : ∀ a, w304640 σ X a = f a := fun a => by
    rw [w304640, w114966, ENNReal.toReal_ofReal (h0 a)]
  rw [w864695 (by linarith) hf h0 w114966]
  simp_rw [w908846]
  set W := Z ^ ((1 : ℝ) / 3) with hW
  set N := ⌊W⌋₊ with hN
  rw [w108471 f N]
  have w493987 : (N : ℝ) ≤ W := Nat.floor_le (by positivity)
  have w556780 : W < N + 1 := Nat.lt_floor_add_one W
  have hsplit : ((∫ a in -W..(-N : ℝ), f a) + ∫ a in (-N : ℝ)..(-N : ℝ) + ((2 * N : ℕ) : ℝ), f a) +
      ∫ a in (-N : ℝ) + ((2 * N : ℕ) : ℝ)..W, f a = ∫ a in -W..W, f a := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hmid := w802656 hf h0 hm hmono hanti (-N) (2 * N)
  have w237077 : ∀ p q : ℝ, |q - p| ≤ 1 → |∫ a in p..q, f a| ≤ 2 * √(X / 27) := fun p q hpq => by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := 2 * √(X / 27))
      fun x _ => ?_).trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hm x
    · exact mul_le_of_le_one_right (by positivity) hpq
  have hL := w237077 (-W) (-N) (by rw [abs_le]; constructor <;> linarith)
  have hR := w237077 ((-N : ℝ) + ((2 * N : ℕ) : ℝ)) W
    (by push_cast; rw [abs_le]; constructor <;> linarith)
  have w432456 : 10 * √(X / 27) ≤ 4 * X ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (show 0 ≤ X / 27 by linarith), Real.sq_sqrt (show 0 ≤ X by linarith),
      Real.sqrt_nonneg (X / 27), Real.sqrt_nonneg X]
  rw [← hsplit]
  rw [abs_le] at hmid hL hR ⊢
  constructor <;> linarith [hmid.1, hmid.2, hL.1, hL.2, hR.1, hR.2]

end w387988.w304991
