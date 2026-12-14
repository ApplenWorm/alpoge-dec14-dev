import P.M77963
import P.M93026
import P.M63148
import P.M67266
import P.M92387

set_option autoImplicit false
noncomputable section
namespace w399838.w276988
open Matrix w581521 w581521.L
open w810138 (w163463 w654877)

theorem w816499 {D : w063846} {R : ℕ} (hR : w524132 R) (hn : D.n ≤ R) {U : w508236 D.n} {y : w295602 D.n ℝ} {N : ℕ} {v : w427199 D.n ℤ}
    {P : w473129 D.n} (hP : w421579 R P) (hr : D.v035323 P (1 / R) y) (o : D.w496948 U y) (d : D.v547096 U N v) (i j : Fin D.n) :
    |(v i j : ℝ)| ≤ (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) := by
  obtain ⟨hy, χ, w⟩ := hr
  obtain ⟨b, rfl⟩ : ∃ b : Fin D.n → w295602 D.n ℤ, v = (of b)ᵀ :=
    ⟨fun i => v *ᵥ Pi.single i 1, by ext k i; simp [mulVec_single_one]⟩
  have hb : ∀ i, (of b)ᵀ *ᵥ Pi.single i 1 = b i := fun i => by ext k; simp [mulVec_single_one]
  have w747348 : ∀ i, w684624 (b i) ∈ U := fun i => hb i ▸ (d.2 (Pi.single i 1)).1
  have w583709 : ∀ i, ∀ x ∈ U, ((N : ℚ) • w684624 (Pi.single i 1) - w684624 (b i)) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 := fun i =>
    hb i ▸ (d.2 (Pi.single i 1)).2
  set v : w427199 D.n ℤ := (of b)ᵀ with w573381
  have r1 : ∀ x, w163463 v *ᵥ x ∈ w398963 U := fun x => by
    rw [show w163463 v *ᵥ x = ∑ i, x i • w729349 (w684624 (b i)) by ext; simp [v, w729349, w684624, w163463, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v286093.w990276 (w747348 i))
  have r2 : ∀ x ∈ w398963 U, (((N : ℝ) • 1 - w163463 v)ᵀ * w825663 D.L ℝ) *ᵥ x = 0 := fun x hx =>
    v286093.w211200 (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := v286093.w330584 ((N : ℚ) • w684624 (Pi.single i 1) - w684624 (b i)) a
      rw [w583709 i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, w729349, w684624, w163463, h]) hx
  have w080042 : ((N : ℝ) • 1 - w163463 v)ᵀ * D.w569409 y * w163463 v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (v286093.w443828 o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (w825663 D.L ℝ)] at this
    rw [zero_mulVec, show D.w569409 y = -(w825663 D.L ℝ * w178655 D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have w314287 : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have w419095 : (D.w569409 y)ᵀ = D.w569409 y := (v286093.w716345 hy).1
  have u := (v286093.w716345 hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at w080042
  have s : (w163463 v)ᵀ * D.w569409 y = D.w569409 y * w163463 v := smul_right_injective _ w314287.ne' (by
    have := congrArg transpose w080042
    simp only [transpose_smul, transpose_mul, w419095, transpose_transpose, ← mul_assoc] at this
    exact this.trans w080042.symm)
  have q : w163463 v * w163463 v = (N : ℝ) • w163463 v := by
    rw [← nonsing_inv_mul_cancel_left _ (w163463 v * w163463 v) u.isUnit, ← mul_assoc (D.w569409 y), ← s, ← w080042, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, w456038, w475049⟩ := w581521.R.w075301 (e := (N : ℝ)⁻¹ • w163463 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ w314287.ne'])
  have B := w309392 (Fin D.n) R hR (by simpa using hn) (D.w569409 y) (w163463 v) (w163463 P.1) (w163463 P⁻¹.1) (P⁻¹.1 * v * P.1) χ
    ((D.n + 1) * N ^ 2) (by rw [← w581521.R.w064204, P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    (by simp only [w581521.R.w064204]) w u s (by positivity) (by
      rw [trace_smul, inv_smul_eq_iff₀ w314287.ne'] at w475049
      have : (k : ℝ) ≤ D.n := by exact_mod_cast w456038.trans_eq (Fintype.card_fin _)
      rw [q, trace_smul, w475049, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos w314287 w314287])
  have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  generalize P⁻¹.1 * v * P.1 = v' at B e
  have c : ∀ l k, |(P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| ≤ (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R := fun l k => by
    have p1 : |(P.1 i k : ℝ)| ≤ R := by exact_mod_cast (hP i k).1
    have p2 : |(P⁻¹.1 l j : ℝ)| ≤ R := by exact_mod_cast (hP l j).2
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul p1 (B k l) (abs_nonneg _) (Nat.cast_nonneg _)) p2 (abs_nonneg _) (by positivity)
  calc |(v i j : ℝ)| = |∑ l, ∑ k, (P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| := by
        rw [e]; simp only [mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    _ ≤ ∑ l : Fin D.n, ∑ k : Fin D.n, (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => c l k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem w676821 {R n : ℕ} (hn : n ≤ R) : n ^ 2 * (R * (A 1 R * (n + 1)) * R) ≤ A 2 R := by
  have x0 : R < A 1 R := lt_ack_right 6 R
  generalize hx : A 1 R = x at x0
  have h2 : A 2 R = ack 6 x := by rw [← hx]; rfl
  rw [h2]
  have a1 : n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 6 := by
    have : n + 1 ≤ x := by omega
    calc n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 2 * (x * (x * x) * x) := by gcongr <;> omega
      _ = x ^ 6 := by ring
  have a2 : x ^ 6 ≤ 2 ^ (6 * x) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x)).le 6
  have a3 : 6 * x ≤ 2 ^ (x + 5) := by
    have := Nat.lt_two_pow_self (n := x)
    have w574061 : 2 ^ (x + 5) = 2 ^ x * 32 := by rw [pow_add]; norm_num
    omega
  exact a1.trans (a2.trans ((Nat.pow_le_pow_right two_pos a3).trans (w399838.N.w641148 x)))

theorem w499070 {G : ℕ → ℕ} (g : w265480 G) : w164282 G := fun D R b hs l U y N v ⟨P, hP, hr⟩ o d i j => by
  have c := w816499 hs.1 hs.2.1.1 hP hr o d i j
  have k : D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) ≤ b :=
    (w676821 hs.2.1.1).trans ((K.w349825 g (n := 1) (by omega) R).trans l)
  have k' : (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) ≤ b * N ^ 2 := by
    have : ((D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) : ℕ) : ℝ) ≤ b := by exact_mod_cast k
    push_cast at this
    nlinarith [sq_nonneg (N : ℝ)]
  exact_mod_cast c.trans k'

theorem w603316 {F : ℕ → ℕ} (g : w265480 F) : w164282 (w733626 F) := w499070 (w399838.N.w308532 g)

end w399838.w276988
