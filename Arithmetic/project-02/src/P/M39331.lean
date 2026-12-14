import P.M53953

noncomputable section

namespace w439130.v917244.w306963

open MvPolynomial

variable {σ τ F : Type} [Field F]

section Dir

variable [Fintype σ]

theorem w934988 (x u : σ → F) (p q : MvPolynomial σ ℤ) : v680926 x u (p + q) = v680926 x u p + v680926 x u q := by
  simp only [v680926, map_add, mul_add, Finset.sum_add_distrib]

theorem w991753 (x u : σ → F) (p q : MvPolynomial σ ℤ) : v680926 x u (p - q) = v680926 x u p - v680926 x u q := by
  simp only [v680926, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem w280072 (x u : σ → F) (p q : MvPolynomial σ ℤ) :
    v680926 x u (p * q) = v680926 x u p * aeval x q + aeval x p * v680926 x u q := by
  unfold v680926
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem w085363 (x u : σ → F) (c : ℤ) : v680926 x u (C c) = 0 := by
  simp only [v680926, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]

theorem w760681 (x u : σ → F) (l : σ) : v680926 x u (X l) = u l := by
  unfold v680926
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [pderiv_X_of_ne (Ne.symm hb), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ l) h), pderiv_X_self, map_one, mul_one]

theorem w755715 (x u : σ → F) (b : σ) (e : ℕ) : v680926 x u (X b ^ e) * x b = e * u b * x b ^ e := by
  induction e with
  | zero => rw [pow_zero, ← C_1, w085363]; simp
  | succ e ih =>
    rw [pow_succ, w280072, map_pow, aeval_X, w760681]
    push_cast
    linear_combination x b * ih

theorem w998001 [Fintype τ] (φ : σ → MvPolynomial τ ℤ) (x u : τ → F) (P : MvPolynomial σ ℤ) :
    v680926 x u (bind₁ φ P) = v680926 (fun a => aeval x (φ a)) (fun a => v680926 x u (φ a)) P := by
  induction P using MvPolynomial.induction_on
  next c => rw [bind₁_C_right, w085363, w085363]
  next p q hp hq => rw [map_add, w934988, w934988, hp, hq]
  next p n hp => rw [map_mul, w280072, w280072, hp, bind₁_X_right, w760681, aeval_bind₁, aeval_X]

theorem w399216 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z : σ → F) :
    aeval (c • z) r = c ^ m * aeval z r := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hr.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem w423664 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z u : σ → F) :
    v680926 (c • z) (c • u) r = c ^ m * v680926 z u r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, ha⟩ : ∃ a, r = C a :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hr.totalDegree_le)⟩
    rw [ha, w085363, w085363, mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold v680926
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hr.pderiv (i := l)
    rw [Nat.add_sub_cancel] at h
    rw [w399216 h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Dir

end w439130.v917244.w306963
