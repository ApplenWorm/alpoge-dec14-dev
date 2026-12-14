import P.M82585

noncomputable section

namespace w439130.v861911.v006515

open MvPolynomial

namespace w950019

theorem w439672 {q D : ℕ} (ν : Fin q →₀ ℕ) (h : ν.degree = D) : ν ∈ w111896 q D := by
  refine Finset.mem_map.2 ⟨⇑ν, Finset.Nat.mem_antidiagonalTuple.2 ?_, ?_⟩
  · rw [← h, Finsupp.degree_eq_sum]
  · ext i
    rfl

end w950019

theorem w326619 : w950019 := by
  intro F _ q D β e w996693 he g hg
  set M : Matrix (w111896 q D) (w111896 q D) F := Matrix.of fun μ ν => (e (w996693 μ)).coeff ν with hM
  set r : w111896 q D → F := fun ν => g.coeff ν with hr
  ext ν
  rw [coeff_C_mul, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hν : ν.degree = D
  · have key := congrFun (Matrix.vecMul_vecMul r M.adjugate M) ⟨ν, w950019.w439672 ν hν⟩
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at key
    simpa [Matrix.vecMul, dotProduct, hM, hr] using key.symm
  · rw [hg.coeff_eq_zero hν, mul_zero]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(he (w996693 μ)).coeff_eq_zero hν, mul_zero]

end w439130.v861911.v006515
