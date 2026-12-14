module
public import P.M29757

public section

namespace w387988

open w351061

private lemma w666054 {ε K : ℝ} (h : w432191 ε K) : 0 < K := by
  have h1 := h 1 le_rfl
  by_contra hK
  have : 0 ≤ (30 * (Nat.fib 1 : ℝ) * w856042 (Nat.fib 1)) ^ (1 + ε) := by positivity
  simp only [Nat.fib_one, Nat.cast_one, one_pow] at h1 this
  nlinarith

theorem w098361 : w669388 := by
  intro hB δ hδ
  obtain ⟨K, hK⟩ := hB (δ / 2) (by positivity)
  set ε := δ / 2 with hε
  have w541066 := w666054 hK
  set A : ℝ := 4 * K * 30 ^ (1 + ε) with hA
  have w921895 : 0 < A := by positivity
  have hz : 0 < 1 + ε := by positivity
  refine ⟨A ^ (-(1 + ε)⁻¹), Real.rpow_pos_of_pos w921895 _, fun n hn => ?_⟩
  set F : ℝ := (Nat.fib n : ℝ) with hF
  set R : ℝ := (w856042 (Nat.fib n) : ℝ)
  have w670555 : 0 < F := by simpa [hF] using Nat.fib_pos.2 hn
  have w203289 : 1 ≤ F := by simpa [hF] using Nat.one_le_iff_ne_zero.2 (Nat.fib_pos.2 hn).ne'
  have w221876 : 0 ≤ R := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) w221876 hz, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul w921895.le, ← Real.rpow_mul w670555.le,
    neg_mul, inv_mul_cancel₀ hz.ne', Real.rpow_neg_one]
  have hbound : F ^ (2 : ℝ) ≤ A * F ^ (1 + ε) * R ^ (1 + ε) := by
    have := hK n hn
    rw [Real.mul_rpow (by positivity) w221876, Real.mul_rpow (by norm_num) w670555.le] at this
    rw [Real.rpow_two, hA]
    linarith
  have w354342 : (1 - δ) * (1 + ε) ≤ 1 - ε := by rw [hε]; nlinarith
  calc A⁻¹ * F ^ ((1 - δ) * (1 + ε)) ≤ A⁻¹ * F ^ (1 - ε) := by
        gcongr
    _ ≤ R ^ (1 + ε) := by
        rw [inv_mul_le_iff₀ w921895]
        have hsplit : F ^ (2 : ℝ) = F ^ (1 - ε) * F ^ (1 + ε) := by
          rw [← Real.rpow_add w670555]; ring_nf
        have hpos : 0 < F ^ (1 + ε) := Real.rpow_pos_of_pos w670555 _
        nlinarith

end w387988
