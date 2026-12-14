module

public import P.M81139
public import P.M06294
public import P.M81603
public import P.M71103
public import P.M79233
public import P.M49636
public import P.M96269
public import P.M10674
public import P.M16932
public import P.M64423
public import P.M75980

@[expose] public section

noncomputable section

namespace w920300.w403676.w409283

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676.w062624 w920300.w403676.v774328

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w823003 {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) (θ x : ℝ) :
    w803127 κ b w669257 θ x ^ 2 = ∑ i ∈ w897269 w669257 b, (2 * (i : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((i : ℝ) - w669257 - θ))).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨w630910, hK⟩ := w457901
  have w055743 : (0 : ℝ) < b := by exact_mod_cast hb
  have w656980 : 2 * w669257 / b = w630910 := by rw [hK]; exact Nat.mul_div_cancel_left w630910 (by omega)
  have w205450 : (w630910 : ℝ) * b = 2 * (w669257 : ℝ) := by
    have : ((2 * w669257 : ℕ) : ℝ) = ((b * w630910 : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hinj : Set.InjOn (· * b) (Finset.Icc 1 (2 * w669257 / b) : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  unfold w897269
  have w581741 : Finset.Icc 1 w630910 = Finset.Ico 1 (w630910 + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_image hinj, w656980, w581741, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  set y : ℝ := x / κ + w669257 + θ with hy
  set m : ℝ := min (max y 0) (2 * (w669257 : ℝ)) with hm
  set k : ℤ := ⌊m / b⌋ with hk
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (by positivity)
  have w944736 : m ≤ 2 * (w669257 : ℝ) := min_le_right _ _
  have w532320 : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hm0 w055743.le)
  have w966832 : k ≤ w630910 := by
    rw [hk, Int.floor_le_iff]
    have : m / b ≤ w630910 := by rw [div_le_iff₀ w055743]; linarith
    push_cast; linarith
  have w409173 : w803127 κ b w669257 θ x = b * k := rfl
  have key : ∀ t ∈ Finset.range w630910, (2 * (((1 + t) * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - w669257 - θ))).indicator (fun _ => (1 : ℝ)) x =
      if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0 := by
    intro t ht
    have w858620 : t < w630910 := Finset.mem_range.1 ht
    have hc0 : (0 : ℝ) < ((1 + t : ℕ) : ℝ) * b := by positivity
    have hcR : ((1 + t : ℕ) : ℝ) * b ≤ 2 * (w669257 : ℝ) := by
      rw [← w205450]
      have : ((1 + t : ℕ) : ℝ) ≤ w630910 := by exact_mod_cast (by omega : 1 + t ≤ w630910)
      exact mul_le_mul_of_nonneg_right this w055743.le
    have hiff : x ∈ Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - w669257 - θ)) ↔ (t : ℤ) < k := by
      rw [Set.mem_Ici]
      have e1 : κ * ((((1 + t) * b : ℕ) : ℝ) - w669257 - θ) ≤ x ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hy]
        push_cast
        constructor
        · intro h
          have := (le_div_iff₀ hκ).2 (by linarith : ((1 + (t : ℝ)) * b - w669257 - θ) * κ ≤ x)
          linarith
        · intro h
          have h' : (1 + (t : ℝ)) * b - w669257 - θ ≤ x / κ := by linarith
          have := (le_div_iff₀ hκ).1 h'
          linarith
      have e2 : (t : ℤ) < k ↔ ((1 + t : ℕ) : ℝ) * b ≤ m := by
        rw [hk, Int.lt_iff_add_one_le, Int.le_floor, le_div_iff₀ w055743]
        push_cast
        constructor <;> intro h <;> linarith
      have w694113 : ((1 + t : ℕ) : ℝ) * b ≤ m ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hm, le_min_iff, le_max_iff]
        constructor
        · rintro ⟨h | h, -⟩
          · exact h
          · linarith
        · intro h
          exact ⟨Or.inl h, hcR⟩
      rw [e1, e2, w694113]
    by_cases h : (t : ℤ) < k
    · rw [Set.indicator_of_mem (hiff.2 h), if_pos h]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hx => h (hiff.1 hx)), if_neg h]
      ring
  rw [Finset.sum_congr rfl key]
  set w292208 : ℕ := k.toNat with w999132
  have w629548 : (w292208 : ℤ) = k := Int.toNat_of_nonneg w532320
  have w319254 : w292208 ≤ w630910 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ w319254]
  have h1 : ∑ t ∈ Finset.range w292208, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) =
      ∑ t ∈ Finset.range w292208, ((((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2) :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.1 ht; omega)
  have h2 : ∑ t ∈ Finset.Ico w292208 w630910, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (by have := (Finset.mem_Ico.1 ht).1; omega)
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun t : ℕ => ((t : ℝ) * b) ^ 2) w292208, w409173]
  have : ((w292208 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast w629548
  rw [this]
  push_cast
  ring

theorem w270367 {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ a : ℝ}
    (h0 : -κ * ((w669257 : ℝ) + θ) ≤ a) (h1 : a < κ * ((w669257 : ℝ) + b - θ)) :
    w763058 κ b w669257 θ a = w803127 κ b w669257 θ a := by
  obtain ⟨w630910, hK⟩ := w457901
  have w055743 : (0 : ℝ) < b := by exact_mod_cast hb
  have w205450 : (b : ℝ) * w630910 = 2 * (w669257 : ℝ) := by
    have : ((2 * w669257 : ℕ) : ℝ) = ((b * w630910 : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  unfold w763058 w803127
  set y : ℝ := a / κ + w669257 + θ with hy
  have hy0 : 0 ≤ y := by
    have : -((w669257 : ℝ) + θ) ≤ a / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    linarith
  have hy1 : y < 2 * (w669257 : ℝ) + b := by
    have : a / κ < (w669257 : ℝ) + b - θ := by
      rw [div_lt_iff₀ hκ]
      linarith
    linarith
  rw [max_eq_left hy0]
  rcases le_or_gt y (2 * (w669257 : ℝ)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    have hR : 2 * (w669257 : ℝ) / b = w630910 := by
      rw [← w205450]
      field_simp
    have hfl : ⌊y / b⌋ = ⌊2 * (w669257 : ℝ) / b⌋ := by
      rw [hR, Int.floor_natCast, Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ w055743]
        push_cast
        linarith
      · rw [div_lt_iff₀ w055743]
        push_cast
        linarith
    rw [hfl]

theorem w580891 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b)
    (htop : ∀ x ≤ -κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊤)
    (hbot : ∀ x > κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊥) (q : ℕ) :
    w225675 (w596062 c g hg hκ b w669257 θ q) ^ 2 = q * w243430 w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) := by
  set x : w560912 (M.Sub (Fin q)) := c.w324956 g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (w560912.w663959 x x) := (w560912.w254733 x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.v008408 := by unfold w560912.v008408; infer_instance
  have w055743 : (0 : ℝ) < b := by exact_mod_cast hb
  have w424931 : ∀ y, x.step y = (c.step y).w324956 g q := fun y => w023178.w120855 _ _
  have hlo : -κ * ((w669257 : ℝ) + θ) ≤ -κ * ((w669257 : ℝ) - b) := by nlinarith [mul_nonneg hκ.le hθ]
  have hhi : κ * ((w669257 : ℝ) + b - θ) > κ * ((w669257 : ℝ) - b) := by
    nlinarith [mul_pos hκ (by linarith : (0 : ℝ) < 2 * b - θ)]
  have w800715 : x.v008408.real (Set.Iio (-κ * ((w669257 : ℝ) + θ))) = 0 := by
    rw [w560912.w600026, w322504.w230914, w424931, htop _ hlo, w904492.w657597.w476950 _ hg, w657597.w729159, w322504.w038050,
      w322504.w414012, Fintype.card_fin, Fintype.card_unit, hM]
    ring
  have w539582 : x.v008408.real (Set.Ici (κ * ((w669257 : ℝ) + b - θ))) = 0 := by
    rw [w560912.w212221, w322504.w230914, w424931, hbot _ hhi, w904492.w657597.w476950 _ hg, w657597.w729159, w322504.w629957,
      mul_zero]
  have w532567 : x.v008408 (Set.Iio (-κ * ((w669257 : ℝ) + θ)) ∪ Set.Ici (κ * ((w669257 : ℝ) + b - θ))) = 0 :=
    MeasureTheory.measure_union_null
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 w800715)
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 w539582)
  have hnot : ∀ᵐ a ∂x.v008408, a ∉ Set.Iio (-κ * ((w669257 : ℝ) + θ)) ∪ Set.Ici (κ * ((w669257 : ℝ) + b - θ)) := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using w532567
  have hae : ∀ᵐ a ∂x.v008408, w763058 κ b w669257 θ a ^ 2 = w803127 κ b w669257 θ a ^ 2 := by
    filter_upwards [hnot] with a ha
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ici, not_or, not_lt] at ha
    rw [w270367 hκ hb w457901 ha.1 (not_le.1 ha.2)]
  have hmeas : Measurable (w763058 κ b w669257 θ) := (w337972 hκ b w669257 θ).1.measurable
  rw [w560912.w748461, w596062, w560912.w927665.w053346,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    MeasureTheory.integral_congr_ae hae]
  simp_rw [w823003 hκ hb w457901 θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold w243430
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    w560912.w212221, smul_eq_mul, mul_one, w322504.w230914, w424931, w904492.w657597.w476950 _ hg]
  beta_reduce
  ring

end w920300.w403676.w409283

namespace w920300.w403676.v774328

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem v798563 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b)
    (htop : ∀ x ≤ -κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊤)
    (hbot : ∀ x > κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊥) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (v387518 c g hg hκ b w669257 θ q) (w459726 (0 : M.F) q) ≤
        √(q : ℝ) * (√(w243430 w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ)))) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (v387518 c g hg hκ b w669257 θ q) (w459726 (0 : M.F) q) = w225675 (w596062 c g hg hκ b w669257 θ q) := by
    rw [dist_comm]
    exact w809199 _ _
  rw [hd]
  exact (le_abs_self _).trans
    (Real.abs_le_sqrt (w920300.w403676.w409283.w580891 hM c hg hκ hb w457901 hθ w511358 htop hbot q).le)

end w920300.w403676.v774328
