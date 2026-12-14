module
public import P.M41247

public section

namespace w439130.w611278

open Matrix Real

private lemma w000954 {g d : ℕ} (P : MvPolynomial (Fin g) ℂ)
    (hP : P.totalDegree ≤ d) (v : Fin g → ℝ) {B : ℝ} (hB : 1 ≤ B) (w573381 : ∀ i, |v i| ≤ B) :
    ‖MvPolynomial.eval (fun i => (v i : ℂ)) P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * B ^ d := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have w795580 : ∑ i, m i ≤ d := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hP
  calc ∏ i, ‖(v i : ℂ) ^ m i‖ ≤ ∏ i, B ^ m i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (w573381 i) _
    _ = B ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ d := pow_le_pow_right₀ hB w795580

private lemma w288214 {r x R N S : ℝ} (hr : |r| ≤ R) (hN : 1 ≤ N) (hx : |x| ≤ S)
    (hS : 0 ≤ S) : |r + N * x| ≤ (1 + max R 0) * N * (1 + S) := by
  have hR : |r| ≤ max R 0 := hr.trans (le_max_left _ _)
  have w221876 : 0 ≤ max R 0 := le_max_right _ _
  have w374197 : |N * x| ≤ N * S := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hx (by linarith)
  calc |r + N * x| ≤ |r| + |N * x| := abs_add_le _ _
    _ ≤ max R 0 + N * S := add_le_add hR w374197
    _ ≤ (1 + max R 0) * N * (1 + S) := by nlinarith [mul_nonneg w221876 hS]

private lemma w884394 {N a C₁ c w550267 w249891 w493302 S : ℝ} (hN : 0 ≤ N) (ha : a ≤ C₁)
    (hC : 2 * C₁ ≤ N) (hS : 0 ≤ S) (h₁ : N * (N - a) * w550267 ≤ w249891 - w493302) (h₂ : c ^ 2 * S ≤ w550267) :
    exp (-π * w249891) ≤ exp (-π * w493302) * exp (-(π * c ^ 2 * N ^ 2 / 2) * S) := by
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have e₁ : N ^ 2 / 2 ≤ N * (N - a) := by nlinarith
  have e₂ : 0 ≤ c ^ 2 * S := by positivity
  have e₃ : N ^ 2 / 2 * (c ^ 2 * S) ≤ N * (N - a) * w550267 :=
    mul_le_mul e₁ h₂ e₂ (by nlinarith)
  have e₄ : π * (N ^ 2 / 2 * (c ^ 2 * S)) ≤ π * (w249891 - w493302) :=
    mul_le_mul_of_nonneg_left (e₃.trans h₁) pi_pos.le
  nlinarith

private lemma w760466 {N t : ℝ} (d : ℕ) (hN : 0 ≤ N) (ht : 2 * N ≤ t) :
    N ^ d * exp (-t) ≤ d.factorial * exp (-N) := by
  have h₁ : N ^ d ≤ d.factorial * exp N := by
    have h := pow_div_factorial_le_exp N hN d
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have h₂ : exp N * exp (-t) ≤ exp (-N) := by
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith)
  calc N ^ d * exp (-t) ≤ d.factorial * exp N * exp (-t) := by gcongr
    _ = d.factorial * (exp N * exp (-t)) := by ring
    _ ≤ d.factorial * exp (-N) := by gcongr

theorem w732483 : w403387 := by
  intro w060308 w254330 g d c C R hc
  obtain ⟨K₀, hK₀⟩ := w254330 g d
  refine ⟨max (max 1 (2 * max (2 * g * C * R / c) 0)) (2 / c ^ 2),
    max K₀ 0 * (1 + max R 0) ^ d * d.factorial, 1, one_pos, ?_⟩
  intro N hN Y hY w hw P hP
  have hN1 : (1 : ℝ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have w415848 : 2 * max (2 * g * C * R / c) 0 ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have w291209 : 2 / c ^ 2 ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w221876 : 0 ≤ max R 0 := le_max_right _ _
  have w133564 : 2 ≤ c ^ 2 * N := by
    rw [div_le_iff₀ (by positivity)] at w291209
    linarith
  have w342257 : 2 * (N : ℝ) ≤ π * c ^ 2 * N ^ 2 / 2 := by
    have h4 : 2 * (N : ℝ) ≤ c ^ 2 * N ^ 2 := by nlinarith
    have h5 : 3 * (c ^ 2 * N ^ 2) ≤ π * (c ^ 2 * N ^ 2) :=
      mul_le_mul_of_nonneg_right pi_gt_three.le (by positivity)
    linarith
  have ht : 1 ≤ π * c ^ 2 * (N : ℝ) ^ 2 / 2 := by linarith
  have hA : 1 ≤ (1 + max R 0) * (N : ℝ) := by nlinarith
  obtain ⟨hsum, htail⟩ := hK₀ (π * c ^ 2 * N ^ 2 / 2) ((1 + max R 0) * N) ht hA
  have hbound : ∀ k : Fin g → ℤ,
      ‖MvPolynomial.eval (fun i => (w362851 w N k i : ℂ)) P‖ *
          exp (-π * (w362851 w N k ⬝ᵥ Y *ᵥ w362851 w N k)) ≤
        (∑ m ∈ P.support, ‖P.coeff m‖) * exp (-π * (w ⬝ᵥ Y *ᵥ w)) *
          (((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d *
            exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2)) := by
    intro k
    obtain ⟨hg₁, hg₂⟩ := w060308 g c C R N Y w k hc w595136 hY hw
    have hS : 0 ≤ ∑ i, |(k i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hB : 1 ≤ (1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|) := by nlinarith
    have w724196 := w000954 P hP (w362851 w N k) hB fun i =>
      w288214 (hw i) hN1
        (Finset.single_le_sum (f := fun j => |(k j : ℝ)|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)) hS
    have w354342 := w884394 w595136 (le_max_left _ 0) w415848
      (Finset.sum_nonneg fun i _ => sq_nonneg (k i : ℝ)) hg₁ hg₂
    calc _ ≤ ((∑ m ∈ P.support, ‖P.coeff m‖) *
            ((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d) *
          (exp (-π * (w ⬝ᵥ Y *ᵥ w)) *
            exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2)) :=
          mul_le_mul w724196 w354342 (exp_pos _).le
            (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hSP : 0 ≤ ∑ m ∈ P.support, ‖P.coeff m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM : ∀ k : Fin g → ℤ, 0 ≤ ((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d *
      exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2) := fun k => by
    have hS : 0 ≤ ∑ i, |(k i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    positivity
  have w201631 : ∀ k : Fin g → ℤ, 0 ≤
      ‖MvPolynomial.eval (fun i => (w362851 w N k i : ℂ)) P‖ *
        exp (-π * (w362851 w N k ⬝ᵥ Y *ᵥ w362851 w N k)) := fun k => by positivity
  have hsum' : Summable fun k : Fin g → ℤ =>
      ((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d *
        exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2) := by
    refine hsum.congr fun k => ?_
    ring_nf
  have w301880 := hsum'.mul_left ((∑ m ∈ P.support, ‖P.coeff m‖) * exp (-π * (w ⬝ᵥ Y *ᵥ w)))
  have w491845 := Summable.of_nonneg_of_le w201631 hbound w301880
  refine ⟨w491845, ?_⟩
  have w269260 := Summable.of_nonneg_of_le
    (f := fun k : Fin g → ℤ =>
      ‖MvPolynomial.eval (fun i => (w362851 w N k i : ℂ)) P‖ *
        exp (-π * (w362851 w N k ⬝ᵥ Y *ᵥ w362851 w N k)))
    (g := fun k : Fin g → ℤ => if k = 0 then 0 else
      ‖MvPolynomial.eval (fun i => (w362851 w N k i : ℂ)) P‖ *
        exp (-π * (w362851 w N k ⬝ᵥ Y *ᵥ w362851 w N k)))
    (fun k => by split_ifs <;> [exact le_rfl; exact w201631 k])
    (fun k => by split_ifs <;> [exact w201631 k; exact le_rfl]) w491845
  have w163310 := Summable.of_nonneg_of_le
    (f := fun k : Fin g → ℤ =>
      ((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d *
        exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2))
    (g := fun k : Fin g → ℤ => if k = 0 then 0 else
      ((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d *
        exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2))
    (fun k => by split_ifs <;> [exact le_rfl; exact hM k])
    (fun k => by split_ifs <;> [exact hM k; exact le_rfl]) hsum'
  have w865978 : ∑' k : Fin g → ℤ, (if k = 0 then 0 else
      ((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d *
        exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2)) ≤
      K₀ * ((1 + max R 0) * N) ^ d * exp (-(π * c ^ 2 * N ^ 2 / 2)) := by
    refine le_of_eq_of_le (tsum_congr fun k => ?_) htail
    split_ifs <;> ring_nf
  have w421684 : ((1 + max R 0) * N) ^ d * exp (-(π * c ^ 2 * N ^ 2 / 2)) ≤
      (1 + max R 0) ^ d * d.factorial * exp (-1 * N) := by
    calc ((1 + max R 0) * N) ^ d * exp (-(π * c ^ 2 * N ^ 2 / 2)) =
          (1 + max R 0) ^ d * ((N : ℝ) ^ d * exp (-(π * c ^ 2 * N ^ 2 / 2))) := by
            rw [mul_pow]; ring
      _ ≤ (1 + max R 0) ^ d * (d.factorial * exp (-N)) :=
          mul_le_mul_of_nonneg_left (w760466 d w595136 w342257) (by positivity)
      _ = _ := by rw [neg_one_mul]; ring
  have hK : K₀ * ((1 + max R 0) * N) ^ d * exp (-(π * c ^ 2 * N ^ 2 / 2)) ≤
      max K₀ 0 * ((1 + max R 0) ^ d * d.factorial * exp (-1 * N)) := by
    rw [mul_assoc]
    calc K₀ * (((1 + max R 0) * N) ^ d * exp (-(π * c ^ 2 * N ^ 2 / 2))) ≤
          max K₀ 0 * (((1 + max R 0) * N) ^ d * exp (-(π * c ^ 2 * N ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left w421684 (le_max_right _ _)
  calc ∑' k : Fin g → ℤ, (if k = 0 then 0 else
          ‖MvPolynomial.eval (fun i => (w362851 w N k i : ℂ)) P‖ *
            exp (-π * (w362851 w N k ⬝ᵥ Y *ᵥ w362851 w N k))) ≤
        ∑' k : Fin g → ℤ, (∑ m ∈ P.support, ‖P.coeff m‖) * exp (-π * (w ⬝ᵥ Y *ᵥ w)) *
          (if k = 0 then 0 else
            ((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d *
              exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2)) := by
        refine Summable.tsum_le_tsum (fun k => ?_) w269260 (w163310.mul_left _)
        split_ifs
        · simp
        · exact hbound k
    _ = (∑ m ∈ P.support, ‖P.coeff m‖) * exp (-π * (w ⬝ᵥ Y *ᵥ w)) *
          ∑' k : Fin g → ℤ, (if k = 0 then 0 else
            ((1 + max R 0) * N * (1 + ∑ i, |(k i : ℝ)|)) ^ d *
              exp (-(π * c ^ 2 * N ^ 2 / 2) * ∑ i, (k i : ℝ) ^ 2)) := tsum_mul_left
    _ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * exp (-π * (w ⬝ᵥ Y *ᵥ w)) *
          (max K₀ 0 * ((1 + max R 0) ^ d * d.factorial * exp (-1 * N))) :=
        mul_le_mul_of_nonneg_left (w865978.trans hK) (mul_nonneg hSP (exp_pos _).le)
    _ = _ := by ring

end w439130.w611278
