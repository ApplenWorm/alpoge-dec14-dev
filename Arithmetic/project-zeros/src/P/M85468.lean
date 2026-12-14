module

public import P.M40157

@[expose] public section

namespace w883580.w129986
theorem w182686 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h0 : 0 < s.re) (hs1 : s ≠ 1) (hz : χ.LFunction s = 0) :
    χ.primitiveCharacter.LFunction s = 0 := by
  have hL := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (s := s) (Or.inr hs1)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at hL
  rw [hL] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact h
  · exfalso
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp h
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hlt : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re]
      have h1 : ‖χ.primitiveCharacter p‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have h2 : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have h3 : 0 ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
      calc ‖χ.primitiveCharacter p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right h1 h3
        _ < 1 := by rw [one_mul]; exact h2
    have heq : χ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := by
      linear_combination -hp0
    rw [heq, norm_one] at hlt
    exact lt_irrefl _ hlt

end w883580.w129986
