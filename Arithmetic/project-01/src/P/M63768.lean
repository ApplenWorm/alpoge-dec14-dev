import P.M92620

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

namespace w497794

theorem w308687 (A : v166225) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.w546686 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.w530411 U') =
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (U ⊔ U')) (A.B.w199037 ℓ U ⊔ A.B.w199037 ℓ U') := by
  have cast : w837720 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [w585747.w546686, cast, A.B.w789482, v747052.Sub.w182493, v747052.Sub.v117787]

theorem w492011 (A : v166225) {U U' : A.M.Sub Unit} (hU : A.v968609 U) (hU' : A.v968609 U') :
    A.B.w752167 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.w530411 U') ≠ ∞ :=
  A.dg.summable _ _ (v747052.v968609.w530411 hU hU')

theorem w760829 {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem v372974 {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end w497794

open w497794 in
theorem w010903 : w497794 := by
  intro A U U' hU hU'
  have h := w492011 A hU hU'
  simp only [w585747.w752167, w308687] at h
  exact ⟨w760829 h, v372974 h⟩

end w439130.w906888.v602443.w961244
