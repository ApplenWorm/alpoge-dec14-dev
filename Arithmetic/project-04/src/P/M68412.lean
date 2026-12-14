module
public import P.M98314

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private theorem w092171 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ w698702 w (n : L) := by
  unfold w698702
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

theorem w870940 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {x y : ℕ} (hy : y ≠ 0) (h : w698702 w ((x : L) * y) = 0) : w698702 w (x : L) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  · have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
    have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
    have hmul : w698702 w ((x : L) * y) = w698702 w (x : L) + w698702 w (y : L) := by
      unfold w698702
      rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
        ((Valuation.ne_zero_iff _).2 hy'), neg_add]
    rw [hmul] at h
    have := w092171 w x
    have := w092171 w y
    omega

end w387988.v622112
