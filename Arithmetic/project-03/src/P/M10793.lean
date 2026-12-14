module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473
theorem w130852 {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (φ : R[X]) (x y : R) :
    x * w011551 (n - 1) (derivative φ) x y + y * w011551 (n - 1) (n • φ - X * derivative φ) x y =
      n * w011551 n φ x y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : ∀ i, ((m + 1) • φ - X * derivative φ).coeff i = (((m + 1 : ℕ) : R) - i) * φ.coeff i := by
    intro i
    rcases i with _ | i
    · rw [coeff_sub, coeff_smul, coeff_X_mul_zero, nsmul_eq_mul]
      simp
    · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
      push_cast
      ring
  simp only [w011551, Nat.add_sub_cancel, hc, coeff_derivative]
  have h1 : ∑ i ∈ Finset.range (m + 1 + 1), (i : R) * (φ.coeff i * x ^ i * y ^ (m + 1 - i)) =
      x * ∑ i ∈ Finset.range (m + 1), φ.coeff (i + 1) * ((i : R) + 1) * x ^ i * y ^ (m - i) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]
    push_cast
    ring
  have h2 : ∑ i ∈ Finset.range (m + 1 + 1), (((m + 1 : ℕ) : R) - i) * (φ.coeff i * x ^ i * y ^ (m + 1 - i)) =
      y * ∑ i ∈ Finset.range (m + 1), (((m + 1 : ℕ) : R) - i) * φ.coeff i * x ^ i * y ^ (m - i) := by
    rw [Finset.sum_range_succ, Finset.mul_sum]
    simp only [sub_self, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_add_comm hi, pow_succ]
    ring
  rw [← h1, ← h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem w285514 {k : Type} [Field k] {d : ℕ} {ψ : k[X]} (hd : ψ.natDegree ≤ d) (x : k) {y : k}
    (hy : y ≠ 0) : w011551 d ψ x y = y ^ d * ψ.eval (x / y) := by
  unfold w011551
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← pow_sub_mul_pow y hi, div_pow]
  field_simp

theorem w116658 {R : Type} [CommRing R] {n : ℕ} {φ : R[X]} (hd : φ.natDegree ≤ n) :
    (n • φ - X * derivative φ).natDegree ≤ n - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rcases j with _ | j
  · exact absurd hj (by simp)
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    rcases (show j + 1 = n ∨ n < j + 1 by omega) with h | h
    · rw [← h]
      push_cast
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (show φ.natDegree < j + 1 by omega)]
      simp

theorem w845406 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (φ : R[X]) (x y : R) :
    w011551 n (φ.map f) (f x) (f y) = f (w011551 n φ x y) := by
  simp only [w011551, map_sum, map_mul, map_pow, coeff_map]
end w387988.Integral
