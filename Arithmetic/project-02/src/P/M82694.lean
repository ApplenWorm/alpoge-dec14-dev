import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w659497

variable {F : Type} [Field F] [NumberField F]

lemma w344070 {x : F} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace F, Real.log (v x) =
      -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  have h := NumberField.prod_abs_eq_one hx
  have h2 : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.mpr hx
  have hl := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_one, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne')] at hl
  simp only [Real.log_pow] at hl
  rw [← Real.log_finprod h2]
  linarith

lemma w694172 {x : F} (hx : x ≠ 0) : {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

lemma w097425 (a : F) : {v : FinitePlace F | 1 < v a}.Finite := by
  by_cases ha : a = 0
  · refine Set.finite_empty.subset fun v (w573381 : 1 < v a) => ?_
    rw [ha, map_zero] at w573381
    exact absurd w573381 (by norm_num)
  · exact (w694172 ha).subset fun v w573381 => ne_of_gt w573381

lemma w009120 {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) (v : FinitePlace F) :
    Real.log (v ((R : F) * (if v a < 1 then 1 else a ^ e) / b)) =
      Real.log (v (R : F)) + e * log⁺ (v a) - Real.log (v b) := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have w910205 : v (R : F) ≠ 0 := (FinitePlace.pos_iff.mpr hR').ne'
  have hvb : v b ≠ 0 := (FinitePlace.pos_iff.mpr hb).ne'
  split_ifs with h
  · rw [mul_one, map_div₀, Real.log_div w910205 hvb,
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h.le)]
    ring
  · rw [not_lt] at h
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      norm_num at h
    have hva : v a ≠ 0 := (FinitePlace.pos_iff.mpr ha).ne'
    rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero w910205 (pow_ne_zero _ hva)) hvb,
      Real.log_mul w910205 (pow_ne_zero _ hva), Real.log_pow,
      Real.posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h)]

lemma v327114 {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) :
    {v : FinitePlace F | v ((R : F) * (if v a < 1 then 1 else a ^ e) / b) ≠ 1}.Finite := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  refine (((w694172 hR').union (w694172 hb)).union (w097425 a)).subset ?_
  intro v w573381
  simp only [Set.mem_ofPred_eq] at w573381
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  apply w573381
  split_ifs with h
  · rw [mul_one, map_div₀, h1, h2, div_one]
  · have : v a = 1 := le_antisymm h3 (not_lt.mp h)
    rw [map_div₀, map_mul, map_pow, h1, h2, this]
    simp

end w659497

theorem w284068 : w659497 := by
  intro F _ _ a b e R c hb hR hc
  obtain rfl : c = fun v => (R : F) * (if v a < 1 then 1 else a ^ e) / b := funext hc
  refine ⟨w659497.v327114 hb hR, ?_⟩
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have w980156 : (Function.support fun v : FinitePlace F => Real.log (v (R : F))).Finite :=
    (w659497.w694172 hR').subset fun v w573381 h1 => w573381 (by simp [h1])
  have w131807 : (Function.support fun v : FinitePlace F => Real.log (v b)).Finite :=
    (w659497.w694172 hb).subset fun v w573381 h1 => w573381 (by simp [h1])
  have w975141 : (Function.support fun v : FinitePlace F => (e : ℝ) * log⁺ (v a)).Finite := by
    refine (w659497.w097425 a).subset fun v w573381 => ?_
    simp only [Function.mem_support] at w573381
    by_contra h
    apply w573381
    rw [(Real.posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg v a)]; exact not_lt.mp h), mul_zero]
  simp_rw [w659497.w009120 hb hR]
  rw [finsum_sub_distrib (w980156.union w975141 |>.subset (Function.support_add _ _)) w131807,
    finsum_add_distrib w980156 w975141, ← mul_finsum, w659497.w344070 hR', w659497.w344070 hb,
    NumberField.logHeight₁_eq]
  have hRs : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R : F)) =
      Module.finrank ℚ F * Real.log R := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w b) - e * log⁺ (w a)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w b) -
        e * ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hRs, hS]
  ring

end w439130.w705092.w113691
