module

public import P.M06618

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField

namespace w188367

def w986759 (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem w747682 (g : ℤ[X]) :
    w023032 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (w986759 g.natDegree i) ((g.coeff i : ℤ) : 𝓞 ℚ) := by
  unfold w023032
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one]
  congr 1
  · congr 1
    ext j
    fin_cases j
    · simp [w986759]
    · simp [w986759]
      omega
  · exact mul_one _

theorem v525716 (g : ℤ[X]) (c : Fin 2 →₀ ℕ) :
    (w023032 g).coeff c = ((0 : ℤ) : 𝓞 ℚ) ∨ (w023032 g).coeff c = ((g.coeff (c 0) : ℤ) : 𝓞 ℚ) := by
  rw [w747682, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (c 0)]
  · by_cases h : w986759 g.natDegree (c 0) = c
    · simp [h]
    · simp [h]
  · intro b _ hb
    split_ifs with h
    · exfalso
      apply hb
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa [w986759] using this
    · rfl
  · intro h
    have : g.natDegree < c 0 := by simpa using h
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]

theorem w337652 (z : ℤ) : w439130.v896959.w168457 ((z : 𝓞 ℚ)) = Real.log (max 1 |(z : ℝ)|) := by
  unfold w439130.v896959.w168457
  have : (((z : 𝓞 ℚ)) : ℚ) = (z : ℚ) := rfl
  rw [this, house_intCast, Int.cast_abs]

end w188367

open w188367 in
theorem w344972 : w188367 := by
  intro g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases v525716 g c with h | h <;> rw [h, w337652]
  · simpa using h0
  · exact hB _

end w439130.w859866
