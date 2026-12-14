import P.M00384

set_option autoImplicit false

open Matrix

namespace w810138.w527224

theorem w185218 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (r : ℤ) :
    M * algebraMap ℤ (Matrix κ κ ℤ) r = r • M := by
  rw [← Algebra.commutes, ← Algebra.smul_def]

theorem w164493 {κ : Type} [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ)
    (hT : ∀ n : ℕ, w488775 (C * (n + 1)) (T ^ n)) (k : ℕ) (a b : κ) :
    |(((T - 1) ^ k) a b : ℝ)| ≤ C * (k + 1) * 2 ^ k := by
  have e : (T - 1) ^ k = ∑ j ∈ Finset.range (k + 1), T ^ j * (-1) ^ (k - j) * (k.choose j : Matrix κ κ ℤ) := by
    rw [sub_eq_add_neg, (Commute.neg_right (Commute.one_right T)).add_pow]
  rw [e, Matrix.sum_apply, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  calc ∑ j ∈ Finset.range (k + 1), |(((T ^ j * (-1) ^ (k - j) * (k.choose j : Matrix κ κ ℤ)) a b : ℤ) : ℝ)|
      ≤ ∑ j ∈ Finset.range (k + 1), C * (k + 1) * (k.choose j : ℝ) := Finset.sum_le_sum fun j hj => by
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hc : ((-1 : Matrix κ κ ℤ)) ^ (k - j) * (k.choose j : Matrix κ κ ℤ) =
            algebraMap ℤ (Matrix κ κ ℤ) ((-1) ^ (k - j) * k.choose j) := by
          rw [map_mul, map_pow, map_neg, map_one, map_natCast]
        rw [mul_assoc, hc, w185218, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
        have h1 : |((((-1) ^ (k - j) * k.choose j : ℤ)) : ℝ)| = k.choose j := by
          push_cast; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact abs_of_nonneg (by positivity)
        have h3 : |(((T ^ j) a b : ℤ) : ℝ)| ≤ C * (k + 1) := by
          have := hT j a b
          rw [Int.norm_eq_abs] at this
          have w819175 : 0 ≤ C * (j + 1) := (abs_nonneg _).trans this
          have hj1 : (0 : ℝ) < j + 1 := by positivity
          have hC : 0 ≤ C := nonneg_of_mul_nonneg_left w819175 hj1
          have : (j : ℝ) ≤ k := by exact_mod_cast hjk
          nlinarith
        rw [h1, mul_comm]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = C * (k + 1) * 2 ^ k := by rw [← Finset.mul_sum, h2]

theorem w848841 {κ : Type} [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ) (hD : w385141 4 (T - 1))
    (hT : ∀ n : ℕ, w488775 (C * (n + 1)) (T ^ n)) : ∃ K, (T - 1) ^ K = 0 := by
  by_cases hκ : IsEmpty κ
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨a0⟩ := not_isEmpty_iff.1 hκ
  have hC : 1 ≤ C := by
    have := hT 0 a0 a0
    simpa using this
  choose A hA using hD
  let w056814 : Matrix κ κ ℤ := Matrix.of A
  have w146135 : T - 1 = (4 : ℤ) • w056814 := by
    ext a b; rw [hA a b]; rfl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * C ≤ m := ⟨⌈2 * C⌉₊, Nat.le_ceil _⟩
  have w304552 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  push_cast at w304552
  have hk : C * ((2 * m : ℕ) + 1 : ℝ) < 2 ^ (2 * m) := by
    push_cast
    rw [pow_mul]
    have h4 : ((m : ℝ) + 1) ^ 2 ≤ (2 ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) w304552 2
    have : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [show ((2 : ℝ) ^ 2) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]]
    nlinarith
  refine ⟨2 * m, ?_⟩
  ext a b
  have w700477 := w164493 T C hT (2 * m) a b
  rw [w146135, smul_pow, Matrix.smul_apply, smul_eq_mul] at w700477 ⊢
  have hx : (((w056814 ^ (2 * m)) a b : ℤ) : ℝ) = 0 := by
    by_contra w713276
    have h1 : (1 : ℝ) ≤ |(((w056814 ^ (2 * m)) a b : ℤ) : ℝ)| := by
      have : (w056814 ^ (2 * m)) a b ≠ 0 := fun h => w713276 (by rw [h]; simp)
      exact_mod_cast Int.one_le_abs this
    push_cast at w700477
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at w700477
    have h4 : (4 : ℝ) ^ (2 * m) = 2 ^ (2 * m) * 2 ^ (2 * m) := by
      rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
    have hk' : C * (2 * (m : ℝ) + 1) < 2 ^ (2 * m) := by have := hk; push_cast at this; exact this
    rw [h4] at w700477
    have e1 : (2 : ℝ) ^ (2 * m) * 2 ^ (2 * m) ≤ 2 ^ (2 * m) * 2 ^ (2 * m) * |(((w056814 ^ (2 * m)) a b : ℤ) : ℝ)| :=
      le_mul_of_one_le_right (by positivity) h1
    have e2 : C * (2 * (m : ℝ) + 1) * 2 ^ (2 * m) < 2 ^ (2 * m) * 2 ^ (2 * m) := mul_lt_mul_of_pos_right hk' h5
    linarith
  rw [Matrix.zero_apply]
  exact_mod_cast (show ((4 : ℤ) ^ (2 * m) * (w056814 ^ (2 * m)) a b : ℝ) = 0 by push_cast; rw [hx, mul_zero])

theorem w317477 : w460411 := by
  intro κ _ _ T C hD hT
  classical
  by_contra w713276
  obtain ⟨K, hK⟩ := w848841 T C hD hT
  set ν := T - 1 with hν
  have hex : ∃ N, ν ^ N = 0 := ⟨K, hK⟩
  have hN : ν ^ Nat.find hex = 0 := Nat.find_spec hex
  have hlt : ∀ j < Nat.find hex, ν ^ j ≠ 0 := fun j hj => Nat.find_min hex hj
  have w360284 : 3 ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    apply w713276
    have e : ν ^ 2 = ν ^ Nat.find hex * ν ^ (2 - Nat.find hex) := by rw [← pow_add]; congr 1; omega
    rw [← sq, e, hN, zero_mul]
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex - 3 := ⟨_, rfl⟩
  have w304552 : ν ^ (m + 2) ≠ 0 := hlt _ (by omega)
  have w078760 : ∀ j, 3 ≤ j → ν ^ (m + j) = 0 := fun j hj => by
    rw [show m + j = Nat.find hex + (j - 3) by omega, pow_add, hN, zero_mul]
  have w354342 : ∀ n : ℕ, T ^ n * ν ^ m = ν ^ m + n • ν ^ (m + 1) + (n.choose 2) • ν ^ (m + 2) := by
    intro n
    have w857782 : T = ν + 1 := by rw [hν]; abel
    rw [w857782, (Commute.one_right ν).add_pow, Finset.sum_mul]
    have w220495 : ∀ j, ν ^ j * 1 ^ (n - j) * (n.choose j : Matrix κ κ ℤ) * ν ^ m = (n.choose j) • ν ^ (m + j) :=
      fun j => by
        rw [one_pow, mul_one, mul_assoc, Nat.cast_comm, ← mul_assoc, ← pow_add, ← nsmul_eq_mul', add_comm j m]
    simp only [w220495]
    have hA : ∑ j ∈ Finset.range (n + 1), (n.choose j) • ν ^ (m + j) =
        ∑ j ∈ Finset.range (3 + (n + 1)), (n.choose j) • ν ^ (m + j) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left (n + 1) 3)) fun j _ hj => ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
    rw [hA, Finset.sum_range_add]
    have hB : ∑ x ∈ Finset.range (n + 1), (n.choose (3 + x)) • ν ^ (m + (3 + x)) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [w078760 (3 + x) (by omega), smul_zero]
    rw [hB, add_zero]
    simp [Finset.sum_range_succ, Nat.choose_one_right]
  obtain ⟨a, b, hab⟩ : ∃ a b, (ν ^ (m + 2)) a b ≠ 0 := by
    by_contra h
    push_neg at h
    exact w304552 (Matrix.ext h)
  have hC : 1 ≤ C := by
    have := hT 0 a a
    simpa using this
  have w528902 : (1 : ℝ) ≤ |(((ν ^ (m + 2)) a b : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hab
  set α : ℝ := (((ν ^ m) a b : ℤ) : ℝ)
  set β : ℝ := (((ν ^ (m + 1)) a b : ℤ) : ℝ)
  set γ : ℝ := (((ν ^ (m + 2)) a b : ℤ) : ℝ)
  have hγ : 1 ≤ |γ| := w528902
  set S : ℝ := ∑ c, |(((ν ^ m) c b : ℤ) : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∀ n : ℕ, |α + n * β + (n.choose 2 : ℝ) * γ| ≤ C * (n + 1) * S := fun n => by
    have e : α + n * β + (n.choose 2 : ℝ) * γ = (((T ^ n * ν ^ m) a b : ℤ) : ℝ) := by
      rw [w354342 n, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
      simp only [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rfl
    rw [e, Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [Int.cast_mul, abs_mul]
    have := hT n a c
    rw [Int.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  set K : ℝ := C * S + |α| + |β|
  have hK0 : 0 ≤ K := by
    have : 0 ≤ C * S := mul_nonneg (by linarith) hS
    positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * K + 4 ≤ n := ⟨⌈2 * K + 4⌉₊, Nat.le_ceil _⟩
  have hb := hbound n
  have w009678 : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  rw [w009678] at hb
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have habs := abs_le.1 hb
  have h1 : |(n : ℝ) * (n - 1) / 2 * γ| ≤ C * (n + 1) * S + |α| + n * |β| := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * (n - 1) / 2 * γ) (-(α + n * β))
    have e1 : |-(α + n * β)| ≤ |α| + n * |β| := by
      rw [abs_neg]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg w143865]
    rw [sub_neg_eq_add, show (n : ℝ) * (n - 1) / 2 * γ + (α + n * β) = α + n * β + n * (n - 1) / 2 * γ by ring] at this
    linarith
  have hpos : (0 : ℝ) ≤ n * (n - 1) / 2 := by
    have : (1 : ℝ) ≤ n := by linarith
    positivity
  rw [abs_mul, abs_of_nonneg hpos] at h1
  have h2 : (n : ℝ) * (n - 1) / 2 ≤ (n : ℝ) * (n - 1) / 2 * |γ| := le_mul_of_one_le_right hpos hγ
  have h3 : C * (n + 1) * S + |α| + n * |β| ≤ K * (n + 1) := by
    have hCS : C * (n + 1) * S = C * S * (n + 1) := by ring
    have : 0 ≤ |α| := abs_nonneg _
    have : 0 ≤ |β| := abs_nonneg _
    nlinarith
  nlinarith

end w810138.w527224
