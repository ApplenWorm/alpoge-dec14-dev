module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open Polynomial w351061

theorem w081524 : w133961 := by
  intro F L _ _ _ _ _ P n b ρ hP hn hb hρ
  set Q := P * C P.leadingCoeff⁻¹ with hQ
  have hmonic : Q.Monic := monic_mul_leadingCoeff_inv hP
  have w432456 : aeval ρ Q = 0 := by rw [hQ, map_mul, hρ, zero_mul]
  have w055743 : 0 ≤ b := (w552000 _).trans (hb 0)
  have hcoeff (i : ℕ) : ht (Q.coeff i) ≤ 2 * b := by
    rw [hQ, coeff_mul_C]
    calc ht (P.coeff i * P.leadingCoeff⁻¹) ≤ ht (P.coeff i) + ht P.leadingCoeff⁻¹ := w748277 _ _
      _ ≤ b + b := by rw [w212495]; exact add_le_add (hb i) (hb _)
      _ = 2 * b := by ring
  have hsum : w155489 Q ≤ (n + 1) * (2 * b) := by
    calc w155489 Q ≤ ∑ _i ∈ Finset.range (Q.natDegree + 1), 2 * b :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = (Q.natDegree + 1) * (2 * b) := by simp
      _ ≤ (n + 1) * (2 * b) := by
          gcongr
          rw [hQ, natDegree_mul_leadingCoeff_inv _ hP]
          exact_mod_cast hn
  have w463900 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  calc ht ρ ≤ w155489 Q + Real.log 2 := w887298 hmonic w432456
    _ ≤ 2 * (n + 1) * b + 1 := by linarith

end w387988.w206840
