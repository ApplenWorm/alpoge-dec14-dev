module
public import P.M60225

public section

namespace w439130.w250134.w453766

open NumberField Module MeasureTheory ZSpan NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped nonZeroDivisors NNReal

theorem w602668 : v492185 := by
  intro K _ _ I t ht h
  classical
  let f : InfinitePlace K → ℝ≥0 := fun w => (t w).toNNReal
  have hf (w : InfinitePlace K) : (f w : ℝ) = t w := Real.coe_toNNReal _ (ht w).le
  suffices hvol : minkowskiBound K I < volume (convexBodyLT K f) by
    obtain ⟨a, haI, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt K I hvol
    exact ⟨a, haI, ha0, fun w => hf w ▸ hlt w⟩
  rw [convexBodyLT_volume, ← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K I).ne
    (by finiteness)]
  simp only [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    NNReal.coe_prod, NNReal.coe_pow, hf, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_real_pi,
    Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [← card_add_two_mul_card_eq_rank, two_mul, pow_add, pow_add]
  set X : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * √|(discr K : ℝ)|
  have hX : 0 ≤ X := mul_nonneg (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))
    (Real.sqrt_nonneg _)
  calc _ = X * 2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K := by
        simp only [X, inv_pow]; field_simp
    _ ≤ X * 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
        gcongr; exact Real.two_le_pi
    _ < (∏ w, t w ^ w.mult) * 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
        gcongr
    _ = _ := by ring

end w439130.w250134.w453766
