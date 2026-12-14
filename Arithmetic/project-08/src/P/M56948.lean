module
public import P.M61491
public import P.M31838
public import P.M31153

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Height w351061

private theorem w700517 {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {y : K} (hy : ∀ q : ℚ, y ≠ q) :
    IntermediateField.adjoin ℚ ({y} : Set K) = ⊤ := by
  have : IsSimpleOrder (IntermediateField ℚ K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (hK ▸ Nat.prime_two)
  refine (eq_bot_or_eq_top (IntermediateField.adjoin ℚ ({y} : Set K))).resolve_left fun h => ?_
  have hmem : y ∈ (⊥ : IntermediateField ℚ K) := h ▸ IntermediateField.mem_adjoin_simple_self ℚ y
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact hy q (by simpa using hq.symm)

theorem w173549 : w696490 := by
  intro hS K _ _ x hK hx
  obtain ⟨w115161, D, hD, hint, w795290⟩ := hS K x
  set H := mulHeight₁ x with w736681
  have hH : 1 ≤ H := one_le_mulHeight₁ x
  have hy : ∀ q : ℚ, (D : K) * x ≠ q := by
    intro q hq
    refine hx (q / D) ?_
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (by exact_mod_cast hD.ne'), mul_comm, hq]
  have hbound : ∀ φ : K →+* ℂ, ‖φ ((D : K) * x)‖ ≤ H ^ 2 := by
    intro φ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul w795290 ((norm_embedding_le_house x φ).trans w115161) (norm_nonneg _)
      (by linarith)
  have hdisc := w493383 K _ (H ^ 2) (one_le_pow₀ hH) hint
    (w700517 hK hy) hbound
  have w700731 : Real.log H = 2 * ht x := by
    rw [w736681, w048554, hK, Real.log_exp]
    norm_num
  have w484678 : Real.log (2 * H ^ 2) = Real.log 2 + 2 * Real.log H := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    norm_num
  rw [hK, w484678, w700731, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) = 2 by norm_num] at hdisc
  linarith [Real.log_two_lt_d9]

end w387988.w623502
