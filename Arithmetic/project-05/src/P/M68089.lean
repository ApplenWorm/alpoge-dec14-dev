module
public import P.M00949

@[expose] public section

namespace w439130.w859866.w451509

theorem w143831 (hR : w549642) (hO : w723824) : w458506 := by
  intro f H k hsep w795580 hH hk d hd
  have w110546 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  have hρ : (w576438 f (d ^ k) : ℝ) ≤
      (w405118 f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hR f H k hsep w795580 hH hk d hd
  have hω : (f.natDegree : ℝ) ^ d.primeFactors.card ≤
      (w843416 f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
    have h := hO f.natDegree 100 d (by norm_num) w110546
    simpa only [Nat.cast_ofNat] using h
  calc (w576438 f (d ^ k) : ℝ)
      ≤ (w405118 f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := hρ
    _ ≤ (w405118 f.natDegree H k : ℝ) * ((w843416 f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
    _ = ((w405118 f.natDegree H k * w843416 f.natDegree 100 : ℕ) : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
        push_cast; ring

end w439130.w859866.w451509
