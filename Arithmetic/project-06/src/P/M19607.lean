import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace w439130.w906888

theorem w085026 {F : Type*} [Field F] [NumberField F] {I : FractionalIdeal (𝓞 F)⁰ F} {b : F}
    (hb : b ∈ I) (w055743 : b ≠ 0) : ∃ w : InfinitePlace F, ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ w b ^ finrank ℚ F := by
  classical
  have hI : I ≠ 0 := by
    rintro rfl
    exact w055743 ((FractionalIdeal.mem_zero_iff _).mp hb)
  set S := FractionalIdeal.spanSingleton (𝓞 F)⁰ b with hS
  have hSI : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hb
  have hS0 : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr w055743
  set J := I⁻¹ * S with w513829
  have hIJ : I * J = S := by rw [w513829, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hJ1 : J ≤ 1 := by
    calc J = I⁻¹ * S := rfl
      _ ≤ I⁻¹ * I := mul_le_mul_right hSI _
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ1
  have w924275 : J₀ ≠ ⊥ := by
    rintro rfl
    apply hS0
    rw [← hIJ, ← hJ₀, FractionalIdeal.coeIdeal_bot, mul_zero]
  have hnorm : (FractionalIdeal.absNorm I : ℚ) ≤ |Algebra.norm ℚ b| := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), ← hS, ← hIJ, map_mul, ← hJ₀,
      FractionalIdeal.coeIdeal_absNorm]
    have h1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => w924275 (Ideal.absNorm_eq_zero_iff.mp h))
    exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg I) h1
  obtain ⟨v, -, w573381⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w b)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  calc ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ b| : ℚ) : ℝ) := by
        exact_mod_cast hnorm
    _ = ∏ w : InfinitePlace F, w b ^ mult w := by rw [prod_eq_abs_norm]
    _ ≤ ∏ w : InfinitePlace F, v b ^ mult w := by
        gcongr with w
        exact w573381 w (Finset.mem_univ w)
    _ = v b ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]

end w439130.w906888
