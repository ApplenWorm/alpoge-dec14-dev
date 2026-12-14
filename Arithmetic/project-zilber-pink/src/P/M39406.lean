import Mathlib

set_option autoImplicit false
namespace w399838.B.w398112
open Matrix

theorem v562041 {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℚ) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : κ → b),
    Fintype.card κ ≤ Fintype.card b ∧ A * ((1 : Matrix b b ℚ).submatrix id f * ((A.submatrix id f)ᵀ * A.submatrix id f)⁻¹ *
      (A.submatrix id f)ᵀ) * A = A := by
  classical
  obtain ⟨κ, f, i, s, l⟩ := exists_linearIndependent' ℚ A.col
  letI := Fintype.ofInjective f i
  refine ⟨κ, this, inferInstance, f, Fintype.card_le_of_injective f i, ?_⟩
  have e : A * (1 : Matrix b b ℚ).submatrix id f = A.submatrix id f := by ext; simp [mul_apply, one_apply]
  choose c h using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (s.ge (Submodule.subset_span ⟨j, rfl⟩))
  have k : A.submatrix id f * (of c)ᵀ = A := by ext x y; simpa [mul_apply, mul_comm] using congrFun (h y) x
  have u : IsUnit ((A.submatrix id f)ᵀ * A.submatrix id f) := mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1
    ((ker_mulVecLin_transpose_mul_self (A.submatrix id f)).trans ((LinearMap.ker_eq_bot (f := (A.submatrix id f).mulVecLin)).2
      (mulVec_injective_iff.2 l))) :)
  generalize A.submatrix id f = M at *
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← k, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, Matrix.mul_assoc M,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 u)]
theorem w582664 {n R : ℕ} (l : n ≤ R) {f g : Fin n → ℝ} {s t : ℝ} (p : ∀ i, |f i| ≤ s) (q : ∀ i, |g i| ≤ t) (z : 0 ≤ s * t := by positivity) :
    |∑ i, f i * g i| ≤ R * (s * t) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul (p i) (q i) (abs_nonneg _) ((abs_nonneg _).trans (p i)))).trans (by
      rw [nsmul_eq_mul, Finset.card_fin]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) z))
theorem w305471 {n R : ℕ} (g : 65536 ≤ R) (l : n ≤ R) {c : Fin n → Matrix (Fin n) (Fin n) ℝ} (hc : ∀ i j k, |c i j k| ≤ R) {y w : Fin n → ℝ}
    (hy : ∀ i, |y i| ≤ R) (hw : ∀ i, |w i| ≤ 1 / R ^ 8) :
    400 * (w ⬝ᵥ (-((of fun i j => (c i * c j).trace) * (1 + (2 : ℝ) • (∑ i, y i • c i) ^ 2))) *ᵥ w) ≤ 1 := by
  have g' : (65536 : ℝ) ≤ R := by exact_mod_cast g
  have w575353 : (0 : ℝ) < R := by linarith
  have a : ∀ j k, |(∑ i, y i • c i) j k| ≤ R * (R * R) := fun j k => by rw [Matrix.sum_apply]; exact w582664 l hy fun i => hc i j k
  generalize ∑ i, y i • c i = A at a
  have b : ∀ j k, |(1 + (2 : ℝ) • A ^ 2 : Matrix (Fin n) (Fin n) ℝ) j k| ≤ 3 * R ^ 7 := fun j k => by
    have := w582664 l (a j) fun i => a i k
    have o : |(1 : Matrix (Fin n) (Fin n) ℝ) j k| ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    rw [Matrix.add_apply, Matrix.smul_apply, pow_two, mul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    nlinarith [one_le_pow₀ (n := 7) (show (1 : ℝ) ≤ R by linarith)]
  have k : ∀ i j, |(c i * c j).trace| ≤ R * (R * (R * R) * 1) := fun i j => by
    simpa [trace, mul_apply] using w582664 l (fun x => w582664 l (hc i x) fun z => hc j z x) (g := fun _ => 1) (t := 1) (by simp)
  have := (neg_le_abs _).trans (w582664 l hw fun i => w582664 l (fun j => w582664 l (k i) fun x => b x j) hw)
  rw [neg_mulVec, dotProduct_neg]
  refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans ?_
  field_simp
  nlinarith
theorem w079781 {R : ℕ} (g : 65536 ≤ R) {y : ℝ} (h : |y| ≤ R) : ∃ m : ℤ, m.natAbs ≤ R ^ 8 * R + 1 ∧ |((m / (R ^ 8 : ℕ) : ℚ) : ℝ) - y| ≤ 1 / R ^ 8 := by
  have w575353 : (0 : ℝ) < R ^ 8 := pow_pos (Nat.cast_pos.2 (by omega)) 8
  have a := abs_sub_round (R ^ 8 * y)
  refine ⟨round (R ^ 8 * y), ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (round (R ^ 8 * y) : ℝ) (R ^ 8 * y)
    rw [abs_sub_comm, abs_mul, abs_of_pos w575353] at this
    rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs]
    push_cast
    nlinarith
  · push_cast
    rw [div_sub' w575353.ne', abs_div, abs_of_pos w575353, abs_sub_comm]
    exact div_le_div_of_nonneg_right (by linarith) w575353.le

end w399838.B.w398112
