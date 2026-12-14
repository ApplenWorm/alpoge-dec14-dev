module

public import P.M06294
public import P.M53358
import P.M81603
import P.M71103
import P.M79233
import P.M49636
import P.M96269
import P.M16932
import P.M75980

@[expose] public section

noncomputable section

namespace w920300.w403676.w062624

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w779302 {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) (θ x : ℝ) :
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

theorem w836376 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) (θ : ℝ) (q : ℕ) :
    w225675 (w242690 c g hg hκ b w669257 θ q) ^ 2 = q * w243430 w669257 b (w338620 c κ w669257 θ) := by
  set x : w560912 (M.Sub (Fin q)) := c.w324956 g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (w560912.w663959 x x) := (w560912.w254733 x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.v008408 := by unfold w560912.v008408; infer_instance
  have hmeas : Measurable (w803127 κ b w669257 θ) := (w596653 hκ b w669257 θ).1.measurable
  rw [w560912.w748461, w242690, w560912.w927665.w053346,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  simp_rw [w779302 hκ hb w457901 θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold w243430
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    w560912.w212221, smul_eq_mul, mul_one, w322504.w230914]
  have w424931 : x.step (κ * ((i : ℝ) - w669257 - θ)) = (c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g q :=
    w023178.w120855 _ _
  rw [w424931, w904492.w657597.w476950 _ hg]
  simp only [w338620]
  ring

theorem v798563 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (w043825 c g hg hκ b w669257 θ q) (w459726 (0 : M.F) q) ≤
        √(q : ℝ) * (√(w243430 w669257 b (w338620 c κ w669257 θ)) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (w043825 c g hg hκ b w669257 θ q) (w459726 (0 : M.F) q) = w225675 (w242690 c g hg hκ b w669257 θ q) := by
    rw [dist_comm]
    exact w809199 _ _
  rw [hd]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (w836376 c hg hκ hb w457901 θ q).le)

end w920300.w403676.w062624
