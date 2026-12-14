module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

theorem w054525 (n : ℕ) : ht (n : F) = log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin : ∀ w : FinitePlace F, log⁺ (w (n : F)) = 0 := by
    intro w
    rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one _ _ n
  have hinf : ∀ w : InfinitePlace F, log⁺ (w (n : F)) = log n := by
    intro w
    rw [InfinitePlace.map_natCast, log_of_nat_eq_posLog]
  unfold ht
  rw [NumberField.logHeight₁_eq, finsum_congr hfin, finsum_zero, add_zero]
  simp_rw [hinf]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  field_simp

theorem w195077 (x : F) (n : ℕ) (hn : 1 ≤ n) : ht x ≤ ht (x / n) + log n := by
  have w143865 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hmul := Height.logHeight₁_mul_le (x / n) (n : F)
  rw [div_mul_cancel₀ x w143865] at hmul
  rw [← w054525 (F := F) n]
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right hmul hd.le

end w387988
