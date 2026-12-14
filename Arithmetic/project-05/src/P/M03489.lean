module

public import P.M08967

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField

namespace w502680

variable {F : Type} [Field F]

def w986759 (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem w876505 (g : (𝓞 F)[X]) :
    w366142 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (w986759 g.natDegree i) (g.coeff i) := by
  unfold w366142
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

theorem v525716 (g : (𝓞 F)[X]) (c : Fin 2 →₀ ℕ) :
    (w366142 g).coeff c = 0 ∨ (w366142 g).coeff c = g.coeff (c 0) := by
  rw [w876505, MvPolynomial.coeff_sum]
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

theorem w214858 [NumberField F] : w439130.v896959.w168457 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [w439130.v896959.w168457, h]

end w502680

open w502680 in
theorem w574875 : w502680 := by
  intro F _ _ g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases v525716 g c with h | h <;> rw [h]
  · rw [w214858]
    exact h0
  · exact hB _

end w439130.w859866
