module
public import P.M40439
public import P.M43203

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem w181297 (w889387 : w210971) {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (μ : ℕ) (x₀ x : Fin 2 → M)
    (Q : Polynomial (MvPolynomial (Fin 2) M)) (y : M) (hQ : Q.Monic)
    (hint : ∀ k, w'.valuation M (x₀ k) ≤ 1 ∧ w'.valuation M (x k) ≤ 1)
    (hcoeff : ∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s) ≤ 1)
    (w800715 : ∀ i (s : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s ≠ 0 →
        (Q.natDegree - i) * μ ≤ s 0 + s 1)
    (w432456 : (Q.map (MvPolynomial.eval x)).eval y = 0) (ϖ : M) (hϖ : ϖ ≠ 0)
    (w337904 : ∀ k, w'.valuation M ((x k - x₀ k) ^ 2) ≤ w'.valuation M ϖ) (hy : y ≠ 0) :
    (μ : ℝ) * w698702 w' ϖ ≤ 2 * w698702 w' y := by
  set f : WithZero (Multiplicative ℤ) →*₀ NNReal := WithZeroMulInt.toNNReal (e := 2) two_ne_zero
  have hf : Monotone f := (WithZeroMulInt.toNNReal_strictMono (e := 2) one_lt_two).monotone
  set v : Valuation M NNReal := (w'.valuation M).map f hf
  have w573381 : ∀ a : M, v a = f (w'.valuation M a) := fun _ => rfl
  have w399561 : ∀ a : M, w'.valuation M a ≤ 1 → v a ≤ 1 := fun a ha => by
    rw [w573381, ← map_one f]; exact hf ha
  have w169087 := w889387 M v μ (fun _ => 1) x₀ x Q y (fun _ => one_pos) hQ
    (fun k => ⟨w399561 _ (hint k).1, w399561 _ (hint k).2⟩) (fun i s => w399561 _ (hcoeff i s))
    (fun i s hs => by simpa using w800715 i s hs) w432456
  simp only [Nat.cast_one, div_one, NNReal.rpow_one] at w169087
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k => v (x k - x₀ k))
  rw [← hk₀] at w169087
  have hd : v (x k₀ - x₀ k₀) ^ 2 ≤ v ϖ := by
    rw [← map_pow, w573381, w573381]; exact hf (w337904 k₀)
  have hsq : v y ^ 2 ≤ v ϖ ^ μ :=
    calc v y ^ 2 ≤ (v (x k₀ - x₀ k₀) ^ μ) ^ 2 := pow_le_pow_left₀ (by positivity) w169087 2
      _ = (v (x k₀ - x₀ k₀) ^ 2) ^ μ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ v ϖ ^ μ := pow_le_pow_left₀ (by positivity) hd μ
  have hR : ((v y : ℝ)) ^ 2 ≤ ((v ϖ : ℝ)) ^ μ := by exact_mod_cast hsq
  rw [w573381, w573381, w215793 w' y hy, w215793 w' ϖ hϖ,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
    zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hR
  have w512847 : (μ : ℤ) * w698702 w' ϖ ≤ 2 * w698702 w' y := by push_cast at hR; linarith
  exact_mod_cast w512847

end w387988
