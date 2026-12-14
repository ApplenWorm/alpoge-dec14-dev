import P.M00017

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.w911996.w267896

variable {k : Type} [Field k]

theorem w532035 {a : ℕ} {y : k⸨X⸩} :
    w371391 a y ↔ y ≠ 0 ∧ y.order = -(a : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := fun h => by simp [h] at h1
    have hle : y.order ≤ -(a : ℤ) :=
      HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
    have w112245 : -(a : ℤ) ≤ y.order := by
      by_contra h
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (not_le.mp h))
    have ho : y.order = -(a : ℤ) := le_antisymm hle w112245
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

theorem w558704 {a b : ℕ} {x y : k⸨X⸩} (hx : w371391 a x) (hy : w371391 b y) : w371391 (a + b) (x * y) := by
  rw [w532035] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hy0, hyo, w352298⟩ := hy
  refine ⟨mul_ne_zero hx0 hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hx0 hy0, hxo, hyo]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, w352298, one_mul]

theorem w510329 {a : ℕ} {x : k⸨X⸩} (hx : w371391 a x) (n : ℕ) : w371391 (a * n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero]
    exact ⟨by simp, fun m hm => by
      simp only [CharP.cast_eq_zero, neg_zero] at hm
      simp [HahnSeries.coeff_one, hm.ne]⟩
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact w558704 ih hx

theorem w760046 {a b : ℕ} {y z : k⸨X⸩} (hab : b ≤ a) (hx : w371391 a (y * z)) (hz : w371391 b z) :
    w371391 (a - b) y := by
  rw [w532035] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨w333658, w884877, w147078⟩ := hz
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  refine ⟨hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy0 w333658, w884877] at hxo
    push_cast [hab]; linarith
  · rw [HahnSeries.leadingCoeff_mul, w147078, mul_one] at hxl; exact hxl

theorem w753154 {e : k⸨X⸩} {n : ℕ} (he : w371391 0 e) (hn : (n : k) ≠ 0) (w462571 : e ^ n = 1) :
    e = 1 := by
  have hsum : (∑ i ∈ Finset.range n, e ^ i) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : k⸨X⸩ => x.coeff 0) h
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    have hc : ∀ i, (e ^ i).coeff 0 = 1 := fun i => by
      have := (w510329 he i).1
      simpa using this
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    exact hn h0
  have h := geom_sum_mul e n
  rw [w462571, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsum)

theorem v560693 {g : ℕ} (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w371391 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, w371391 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have w597482 := hY _ h0
  have w722820 := hY _ h1
  have w741114 : Y (2 * g) ≠ 0 := (w532035.mp w597482).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with w954161
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [w954161, mul_assoc, inv_mul_cancel₀ w741114, mul_one]
  have hTm : w371391 1 T := by
    have := w760046 (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ w722820) w597482
    simpa using this
  have w944431 : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ h0
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, ← e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ w741114) this
  have w828013 : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, w944431, mul_comm, hT]
  refine ⟨T, hTm, fun j hj => ?_⟩
  have w022437 : w371391 j (T ^ j) := by simpa using w510329 hTm j
  have w833161 : T ^ j ≠ 0 := (w532035.mp w022437).1
  set e := Y j * (T ^ j)⁻¹ with w768611
  have he : e * T ^ j = Y j := by rw [w768611, mul_assoc, inv_mul_cancel₀ w833161, mul_one]
  have hem : w371391 0 e := by
    have := w760046 (a := j) (b := j) le_rfl (he ▸ hY j hj) w022437
    simpa using this
  have w462571 : e ^ (2 * g + 1) = 1 := by
    have h := hrel j hj
    rw [← he, mul_pow, ← w828013, ← pow_mul, ← pow_mul, mul_comm j] at h
    exact (mul_eq_right₀ (pow_ne_zero _ (w532035.mp hTm).1)).mp h
  rw [← he, w753154 hem hn w462571, one_mul]

theorem w591062 {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ w371391 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, w371391 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := v560693 hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end w439130.w705092.w541206.w911996.w267896
