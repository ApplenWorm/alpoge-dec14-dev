import P.M85779

noncomputable section
namespace w439130.w906888
open NumberField Polynomial w439130.D

variable {F : Type} [Field F] [NumberField F]

theorem w655073 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : w977590 a N G) (hHN : H.natDegree ≤ N) (w403624 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (w932139 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    house (((w818123 G H).coeff m : 𝓞 F) : F) ≤
      N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
  have w723505 : G.Monic := hG.monic
  have w495959 : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have w400209 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have w568790 : ∀ k, w154556 (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    w772017 _ (hG.w145695 k) (w932139 k)
  have w069535 : ∀ k, w154556 (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    w772017 _ (w403624 k) (hHL k)
  obtain ⟨B, w332491⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), w154556 (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [w332491]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => w179942 _)
  have w896707 : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => w568790 k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [w332491]
    linarith
  have hM : ∀ i j, w154556
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' w723505).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [w332491, ← w495959]
    exact w664715 G w723505 i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' w723505).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, w495959]
  have hP : ∀ i j, w154556
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' w723505).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (w628417 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (w477822 _ _).trans (mul_le_mul (w069535 k) ?_ (w179942 _) (by positivity))
    have h := w445458 _ hB0 hM k i j
    rwa [hcard] at h
  have w557112 : w154556 (w818123 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := w127875 _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := w992421 N hs1 w400209 hB0 w896707
  calc house (((w818123 G H).coeff m : 𝓞 F) : F) ≤ w154556 (w818123 G H) := w312155 _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := w557112
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)

theorem w923093 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : w977590 a N G) (hHN : H.natDegree ≤ N) (w403624 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (w932139 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((w818123 G H).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + L) := by
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hQe : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) = Q := by
    rw [hQ]
    push_cast
    ring
  have h := w655073 hL hG hHN w403624 w932139 hHL m
  rw [hQe] at h
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w314142 : (N : ℝ) ≤ Q := by
    rw [hQ]
    have : N ≤ (N + 1) * (N + 2) * (a * N + 1) ^ 2 := by
      have h1 : 1 ≤ (N + 2) * (a * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := (mul_one _).symm
        _ ≤ (N + 1) * ((N + 2) * (a * N + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact_mod_cast this
  have w146387 : (1 : ℝ) ≤ Q := by
    rw [hQ]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have w400209 : 1 ≤ Real.exp L := Real.one_le_exp hL
  set Y : ℝ := Q * Real.exp L with hY
  have w722820 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le w146387 w400209
  have w381300 : (N : ℝ) ≤ Y := w314142.trans (le_mul_of_one_le_right (by linarith) w400209)
  have hfac : (N.factorial : ℝ) ≤ Y ^ N := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    exact h1.trans (pow_le_pow_left₀ w595136 w381300 N)
  have hbound : house (((w818123 G H).coeff m : 𝓞 F) : F) ≤ Y ^ (N * (N + 2)) := by
    refine h.trans ?_
    calc (N.factorial : ℝ) * (Y ^ (N + 1)) ^ N ≤ Y ^ N * (Y ^ (N + 1)) ^ N :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = Y ^ (N * (N + 2)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hmax : max 1 (house (((w818123 G H).coeff m : 𝓞 F) : F)) ≤ Y ^ (N * (N + 2)) :=
    max_le (one_le_pow₀ w722820) hbound
  have w119461 : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (max 1 (house (((w818123 G H).coeff m : 𝓞 F) : F))) ≤ Real.log (Y ^ (N * (N + 2))) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hmax
    _ = N * (N + 2) * (Real.log Q + L) := by
        rw [Real.log_pow, hY, Real.log_mul (by linarith) (Real.exp_pos L).ne', Real.log_exp]
        push_cast
        ring
    _ ≤ N * (N + 2) * (Q + L) := by
        have : (0 : ℝ) ≤ N * (N + 2) := by positivity
        nlinarith

end w439130.w906888
