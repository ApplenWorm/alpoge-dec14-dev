module
public import P.M94702

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma w305458 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    w698702 w (0 : L) = 0 := by
  simp [w698702]

private lemma w761383 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : w698702 w (a * b) = w698702 w a + w698702 w b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  simp only [w698702, map_mul, WithZero.log_mul ha' hb']
  ring

private lemma w200908 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (a : L) (k : ℕ) : w698702 w (a ^ k) = k * w698702 w a := by
  simp only [w698702, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma w808504 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : w698702 w b < w698702 w a) : w.valuation L a < w.valuation L b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  rw [← WithZero.log_lt_log ha' hb']
  simp only [w698702] at h
  omega

theorem w818798 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (P : Polynomial L) (hP : P.Monic) (B : ℝ) (hB : B ≤ 0)
    (hc : ∀ k < P.natDegree, ((P.natDegree - k : ℕ) : ℝ) * B ≤ w698702 w (P.coeff k))
    (x : L) (hx : P.eval x = 0) : B ≤ w698702 w x := by
  by_contra hlt
  push Not at hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [w305458] at hlt
    push_cast at hlt
    linarith
  have w254963 : x ^ P.natDegree ≠ 0 := pow_ne_zero _ hx0
  have w961853 : w.valuation L (x ^ P.natDegree) ≠ 0 := (Valuation.ne_zero_iff _).2 w254963
  have hsum : P.eval x = ∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i + x ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul]
  have hxd : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
    rw [hsum] at hx
    linear_combination hx
  have key : w.valuation L (∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) <
      w.valuation L (x ^ P.natDegree) := by
    apply Valuation.map_sum_lt _ w961853
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, zero_mul, map_zero]
      exact zero_lt_iff.2 w961853
    · apply w808504 w (mul_ne_zero h0 (pow_ne_zero _ hx0)) w254963
      rw [w761383 w h0 (pow_ne_zero _ hx0), w200908, w200908]
      have h1 := hc i hi
      rw [Nat.cast_sub hi.le] at h1
      have hi' : (i : ℝ) < P.natDegree := by exact_mod_cast hi
      have hpos : (0 : ℝ) < P.natDegree - i := by linarith
      have h2 : ((P.natDegree : ℝ) - i) * (w698702 w x : ℝ) < (P.natDegree - i) * B :=
        mul_lt_mul_of_pos_left hlt hpos
      have h3 : (P.natDegree : ℝ) * (w698702 w x : ℝ) <
          (w698702 w (P.coeff i) : ℝ) + i * (w698702 w x : ℝ) := by
        nlinarith
      exact_mod_cast h3
  rw [hxd, Valuation.map_neg] at key
  exact lt_irrefl _ key

end w387988
