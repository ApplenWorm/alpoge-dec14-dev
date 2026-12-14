module
public import P.M53251

@[expose] public section

namespace w439130.v447140.w851393

private theorem w894871 {σ R : Type} [CommSemiring R] {w : σ → ℕ}
    {φ : MvPolynomial σ R} {m : ℕ} (h : φ.IsWeightedHomogeneous w m) (n : ℕ) :
    (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  induction n with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one (σ := σ) (R := R) w
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

private theorem w861735 (E T w P j k : ℕ) (hjk : j ≤ k) (w602379 : k ≤ T) (hE : P * k ≤ E) :
    E + T * w - j * (w + P) = E - P * k + (T - k) * w + (k - j) * (w + P) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, T = j + d + e := ⟨T - (j + d), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, E = P * (j + d) + f := ⟨E - P * (j + d), (Nat.add_sub_cancel' hE).symm⟩
  simp only [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem w500297 : w213354 := by
  intro p _ a b E T w413722 u v Q hQ
  obtain ⟨w297251, w717004⟩ : ∃ w297251 : w101355 p, w297251 = ∑ k ∈ Finset.range (T + 1),
      Polynomial.C (Q.coeff k * u ^ (T - k)) * (Polynomial.X + Polynomial.C (-v)) ^ k := ⟨_, rfl⟩
  have w795580 : w297251.natDegree < T + 1 := by
    rw [w717004]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    rw [Polynomial.natDegree_X_add_C, mul_one]
    exact hk'
  refine ⟨w297251.coeff, ?_, ?_⟩
  · have hcomp : Polynomial.eval₂ Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) w297251 =
        ∑ j ∈ Finset.range (T + 1), Polynomial.C (w297251.coeff j) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j :=
      Polynomial.eval₂_eq_sum_range' _ w795580 _
    rw [← hcomp, w717004]
    simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X]
    conv_lhs => rw [Q.as_sum_range' (T + 1) (Nat.lt_succ_of_le hQ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, add_neg_cancel_right, mul_pow,
      ← pow_sub_mul_pow u hk']
    simp only [map_mul, map_pow]
    ring
  · intro w668883 hu w573381 j
    have w865778 : (-v).IsWeightedHomogeneous (w439130.v447140.wt a b) (w413722 + p * (a + b)) :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule (w646443 p) _ _ _).1
        (neg_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (w646443 p) _ _ _).2 w573381))
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, w717004, Polynomial.finset_sum_coeff]
    refine Submodule.sum_mem _ fun k hk => ?_
    have w602379 : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hjk : j ≤ k
    · by_cases hE : E < p * (a + b) * k
      · rw [(w668883 k).2 hE, zero_mul, zero_mul]
        exact Submodule.zero_mem _
      · rw [MvPolynomial.mem_weightedHomogeneousSubmodule,
          w861735 E T w413722 (p * (a + b)) j k hjk w602379 (Nat.le_of_not_lt hE)]
        have h3 : ((-v) ^ (k - j) * ((k.choose j : ℕ) : w669257 p)).IsWeightedHomogeneous (w439130.v447140.wt a b)
            ((k - j) * (w413722 + p * (a + b))) := by
          have hm := nsmul_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (w646443 p) _ _ _).2
            (w894871 w865778 (k - j))) (k.choose j)
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule, nsmul_eq_mul,
            mul_comm ((k.choose j : ℕ) : w669257 p) _] at hm
          exact hm
        exact (((w668883 k).1).mul (w894871 hu (T - k))).mul h3
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
      exact Submodule.zero_mem _

end w439130.v447140.w851393
