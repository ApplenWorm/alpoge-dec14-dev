import P.M01500

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 NumberField v896959

namespace w147839

variable {F : Type} [Field F] [NumberField F]

theorem w653163 : 2 ≤ w281795 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ w836812 F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp hr
  unfold w281795
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem w735406 (x : 𝓞 F) : 0 ≤ w370835 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem w629561 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem w500956 {x : 𝓞 F} (hx : x ≠ 0) :
    v023688 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold v023688
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (w629561 hx)

theorem w509958 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w370835 (a * b) = w370835 a + w370835 b := by
  unfold w370835
  rw [w500956 (mul_ne_zero ha hb), w500956 ha, w500956 hb, ← add_div, map_mul, Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast w629561 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast w629561 hb)

theorem w170482 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem w936728 (x : 𝓞 F) : w370835 x ≤ w168457 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835 v023688 w168457
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((w170482 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem w174658 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem w212577 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : w168457 x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem w116426 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end w147839

open w147839 in
theorem w715643 (h₁ : w589692) (h₂ : w646504) : w066695 := by
  intro F _ _ u hu
  obtain ⟨v, w573381, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v w573381
  have hμ : 2 ≤ w281795 F := w653163
  have hcu : 1 ≤ Real.exp (w370835 u) := Real.one_le_exp (w735406 u)
  have w144612 : 1 ≤ Real.exp (w370835 v) := Real.one_le_exp (w735406 v)
  obtain ⟨w623420, w340323, w144738, w409406⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, w527116, -, w518073⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < w281795 F := by linarith
  have w677075 : w370835 v ≤ Real.log (3 * w281795 F) := by
    have := w409406
    rw [w509958 hu w573381, w116426 (by positivity)] at this
    linarith
  have w840865 : Real.exp (w370835 v) ≤ 3 * w281795 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * w281795 F)]
    exact Real.exp_le_exp.mpr w677075
  have w776429 : 3 * w281795 F * Real.exp (w370835 v) ≤ 9 * w281795 F ^ 2 := by nlinarith
  have w463900 : Real.log (3 * w281795 F) ≤ Real.log (9 * w281795 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero w573381 hV, w623420, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [w116426 hμ0] at w144738
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ w281795 F)
    linarith
  ·
    have h := w212577 (by nlinarith) w340323
    rw [w116426 (by positivity)] at h
    linarith [w936728 u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have w211296 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * w281795 F * m := by
      intro w
      have w819670 := (hU w).1
      have w869803 := (hM w).2
      have hwu : w (u : F) ≤ m := (w881864 w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at w819670 w869803
      rw [map_mul] at w819670 w869803
      have h1 : w281795 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : w281795 F * w (V : F) ≤ w281795 F * (9 * w281795 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := w212577 (by nlinarith) (w174658 w211296)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact w212577 (by nlinarith) (w527116.trans w776429)
  · exact w518073.trans (Real.log_le_log (by positivity) w776429)

end w439130.w906888.w735106.v105787
