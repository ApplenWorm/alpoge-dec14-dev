import Mathlib

open scoped LaurentSeries
open MvPolynomial Matrix

namespace w439130.w705092.w151119.w438592.w643926.v178736

theorem w465852 {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A]
    {G : MvPolynomial σ R} {d : ℕ} (hG : G.IsHomogeneous d) (t : A) (v : σ → A) :
    aeval (t • v) G = t ^ d * aeval v G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : ∑ i, m i = d := by
    have := hG (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at this
    · simpa using this
    · simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    w795580]
  ring

theorem w413891 {K : Type} [Field K] {u v : Fin 3 → K} (hu : u ≠ 0)
    (h : u ⨯₃ v = 0) : ∃ t : K, v = t • u := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [cross_apply] using congrFun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [cross_apply] using congrFun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [cross_apply] using congrFun h 2
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hu (funext hc)
  refine ⟨v i / u i, funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hi]
  fin_cases i <;> fin_cases j <;> (try simp) <;>
    first | ring1 | linear_combination h0 | linear_combination -h0 | linear_combination h1 |
      linear_combination -h1 | linear_combination h2 | linear_combination -h2

private theorem w321159 {σ R : Type} [CommRing R] (G : MvPolynomial σ R)
    (X : σ → R⸨X⸩) (hX : ∀ i, ∀ n < 0, (X i).coeff n = 0) :
    aeval X G = ((aeval (fun i => PowerSeries.mk fun n : ℕ => (X i).coeff n) G : PowerSeries R) : R⸨X⸩) := by
  have hX' : X = fun i => ((PowerSeries.mk fun n : ℕ => (X i).coeff n : PowerSeries R) : R⸨X⸩) := by
    funext i
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact hX i n h
    · simp only [PowerSeries.coeff_mk]
      congr 1
      omega
  conv_lhs => rw [hX']
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1

theorem w363335 {σ R : Type} [CommRing R] (G : MvPolynomial σ R)
    (X : σ → R⸨X⸩) (hX : ∀ i, ∀ n < 0, (X i).coeff n = 0) {n : ℤ} (hn : n < 0) :
    (aeval X G).coeff n = 0 := by
  rw [w321159 G X hX, PowerSeries.coeff_coe]
  simp [hn]

theorem w692738 {σ R : Type} [CommRing R] (G : MvPolynomial σ R)
    (X : σ → R⸨X⸩) (hX : ∀ i, ∀ n < 0, (X i).coeff n = 0) :
    (aeval X G).coeff 0 = eval (fun i => (X i).coeff 0) G := by
  rw [w321159 G X hX, PowerSeries.coeff_coe]
  simp only [lt_irrefl, ite_false, Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1 : (PowerSeries.constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
    ext
    simp
  rw [aeval_def, eval₂_comp_left, h1]
  show eval₂ _ _ G = eval₂ _ _ G
  congr 1

end w439130.w705092.w151119.w438592.w643926.v178736
