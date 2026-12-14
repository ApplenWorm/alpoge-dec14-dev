import P.M99403

noncomputable section

open MvPolynomial NumberField Module w341306 w341306.w618655

namespace w675311.E.w009958

theorem w865756 {L : Type} [Field L] {x : L} {H H' : ℝ} (l : H ≤ H') (h : v074912 H x) : v074912 H' x :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩

variable {d : ℕ} {K : Type} [Field K] [NumberField K]

theorem up (w283160 : w899759) {r M u : ℕ} {Δ : ℝ} (c : ℕ) (r1 : 1 ≤ r) (M0 : 0 < M) (D1 : 1 ≤ Δ) (du : d ≤ u) :
    Real.exp ((2 * r) ^ c * (1 + Real.log (M * d.factorial : ℕ) + Real.log Δ)) ≤ w236842 ((c + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) r (M * Δ) := by
  have w966260 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 M0
  have d1 : (1 : ℝ) ≤ d.factorial := Nat.one_le_cast.2 d.factorial_pos
  have H0 : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le w966260 D1
  rw [Nat.cast_mul, add_assoc, ← Real.log_mul (by positivity) (by positivity), mul_right_comm, mul_comm (M * Δ)]
  generalize (M : ℝ) * Δ = H at H0
  have s1 : d.factorial * H ≤ w236842 (u.factorial + 0 + 1) r H := by
    have a := (w283160 0 0 _ 0 u.factorial H H r1 H0).2.1
    exact (mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le du)).trans a) (w283160 0 0 _ 0 0 H H r1 H0).1 (by linarith) ((Nat.cast_nonneg _).trans a)).trans
      (w283160 u.factorial 0 _ 0 0 H H r1 H0).2.2.2.1
  have w797778 := one_le_mul_of_one_le_of_one_le d1 H0
  exact (w283160 c 0 _ 0 0 _ H r1 w797778).2.2.2.2.2.2.2.1.trans (((w283160 (c + 1) _ _ _ 0 _ _ r1 w797778).2.2.1 le_rfl le_rfl s1).trans
    ((w283160 (c + 1) (u.factorial + 0 + 1) _ _ 1 H H r1 H0).2.2.2.2.2.2.1 (one_mul _).ge).1)

theorem w240261 (sh : w144199) {x : K} {S : ℝ} (h : v074912 S x) : Height.logHeight₁ x ≤ 3 * (finrank ℚ K * Real.log S) := by
  obtain ⟨⟨t, t0, w014643, i⟩, h⟩ := h
  have S1 : 1 ≤ S := (Nat.one_le_cast.2 t0).trans w014643
  have a1 := (sh K (t * x)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul w014643 (h ι) (norm_nonneg _) (by linarith)⟩
  have a2 := (sh K t).2.1 S S1 ⟨by exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := K) (x := t), fun ι => by rwa [map_natCast, Complex.norm_natCast]⟩
  have a3 := Height.logHeight₁_mul_le (t : K)⁻¹ (t * x)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 t0.ne'), Height.logHeight₁_inv] at a3
  rw [Real.log_mul (by positivity) (by positivity)] at a1
  linarith

theorem v952775 {h S L L' t A J q Q w c c' : ℝ} (h1 : h ≤ c * L + S / (w + A * J * Q + A + 1)) (h2 : S ≤ A * (L' + J * t)) (w702372 : 0 ≤ L') (l : L' ≤ L) (t0 : 0 ≤ t) (w160042 : 0 ≤ A)
    (w847787 : 0 ≤ J) (w579066 : 0 ≤ w) (q0 : 0 < q) (w876792 : q ≤ Q) (cc : c + 1 ≤ c') : h ≤ c' * L + t / q := by
  have w828684 : 0 < Q := q0.trans_le w876792
  have p : 0 ≤ A * J * Q := by positivity
  have a1 : t / Q ≤ t / q := div_le_div_of_nonneg_left t0 q0 w876792
  have a0 : 0 ≤ t / Q := by positivity
  have a2 : S / (w + A * J * Q + A + 1) ≤ L' + t / Q := by
    rw [div_le_iff₀ (by positivity)]
    have : A * (J * t) = t / Q * (A * J * Q) := by field_simp
    nlinarith [mul_nonneg w702372 p, mul_nonneg w702372 w579066, mul_nonneg a0 w579066, mul_nonneg a0 w160042]
  nlinarith

theorem w641148 (sh : w144199) {σ : Type} (F : MvPolynomial σ K) : ∃ H : ℝ, 1 ≤ H ∧ ∀ α, v074912 H (F.coeff α) := by
  have p : 0 ≤ ∑ α ∈ F.support, Real.exp (Height.logHeight₁ (F.coeff α)) := by positivity
  refine ⟨∑ α ∈ F.support, Real.exp (Height.logHeight₁ (F.coeff α)) + 1, by linarith, fun α => w865756 ?_ (sh K _).1⟩
  by_cases m : α ∈ F.support
  · linarith [Finset.single_le_sum (f := fun α => Real.exp (Height.logHeight₁ (F.coeff α))) (fun _ _ => (Real.exp_pos _).le) m]
  · rw [notMem_support_iff.1 m, Height.logHeight₁_zero, Real.exp_zero]
    linarith

theorem fin {r u T m J c M : ℕ} {H H' Δ B h : ℝ} {hy : Fin T → ℝ} (r1 : 1 ≤ r) (w484899 : r ≤ u) (w514675 : T ≤ u) (H0 : 1 ≤ H) (H1 : 1 ≤ H') (D1 : 1 ≤ Δ) (w513829 : H ≤ H' ^ J)
    (w419095 : ∀ i, hy i ≤ 3 * (r * Real.log (w236842 T r (H * Δ)))) (U : Real.exp ((2 * r) ^ (c + 1) * (1 + Real.log M + Real.log Δ)) ≤ B)
    (ht : h ≤ c * (1 + Real.log M + Real.log Δ) + (∑ i, hy i) / ((u + u * (3 * (u * (2 * u) ^ u)) * J * (2 * u) ^ m + u * (3 * (u * (2 * u) ^ u)) : ℕ) + 1)) :
    Real.exp h ≤ B * Real.exp (Real.log H' / ((2 * r) ^ m : ℕ)) := by
  have t0 := Real.log_nonneg H1
  have w702372 := Real.log_nonneg D1
  have w942729 : ∑ i, hy i ≤ (u * (3 * (u * (2 * u) ^ u)) : ℕ) * (1 + Real.log Δ + J * Real.log H') := by
    have a1 : Real.log (2 * (H * Δ)) ≤ 1 + Real.log Δ + J * Real.log H' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), ← Real.log_pow]
      linarith [Real.log_le_log (by positivity) w513829, Real.log_two_lt_d9]
    have a2 : 0 ≤ Real.log (2 * (H * Δ)) := Real.log_nonneg (by nlinarith)
    have a3 : (2 * r) ^ T ≤ (2 * u) ^ u := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) w514675)
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => w419095 i).trans ?_
    rw [Finset.card_fin, nsmul_eq_mul, w236842, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul u, mul_assoc, mul_assoc, mul_assoc, Nat.cast_ofNat]
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right U (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at ht
  refine v952775 ht w942729 (by linarith) (by linarith [Real.log_natCast_nonneg M]) t0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (Nat.cast_le.2 (Nat.pow_le_pow_left (by omega) _)) ?_
  exact_mod_cast (Nat.lt_pow_self (by omega)).le

theorem v485831 {r m : ℕ} {B H' : ℝ} (r1 : 1 ≤ r) (H1 : 1 ≤ H') : w236842 m r (B * Real.exp (Real.log H' / ((2 * r) ^ m : ℕ))) = w236842 m r B * H' ∧
    1 ≤ Real.exp (Real.log H' / ((2 * r) ^ m : ℕ)) := by
  have t0 := Real.log_nonneg H1
  refine ⟨?_, Real.one_le_exp (by positivity)⟩
  rw [w236842, w236842, ← mul_assoc, mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)]

end w675311.E.w009958
