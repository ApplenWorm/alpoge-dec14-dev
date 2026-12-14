import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

open Matrix

private lemma w730622 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-Real.pi * c * ((n : ℝ) + a) ^ 2) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound (c * |a|) hc 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, Real.exp_le_exp]
  have h : -(2 * |a| * |(n : ℝ)|) ≤ 2 * (n : ℝ) * a := by
    have := neg_abs_le (2 * (n : ℝ) * a)
    rwa [abs_mul, abs_mul, abs_two, mul_right_comm] at this
  have key : 0 ≤ ((n : ℝ) + a) ^ 2 - (n : ℝ) ^ 2 + 2 * |a| * |(n : ℝ)| := by
    nlinarith [sq_nonneg a]
  have hpc : 0 ≤ Real.pi * c := (mul_pos Real.pi_pos hc).le
  rw [Int.cast_abs]
  nlinarith [mul_nonneg hpc key]

private lemma w486960 : ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j n, 0 ≤ f j n) →
    (∀ j, Summable (f j)) → Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, h0, hs => by
    have ih := w486960 g (fun j => f j.succ) (fun _ _ => h0 _ _) fun _ => hs _
    have hp := (hs 0).mul_of_nonneg ih (fun n => h0 0 n)
      fun n => Finset.prod_nonneg fun j _ => h0 _ _
    rw [← (Fin.consEquiv fun _ => ℤ).summable_iff]
    convert hp using 1
    funext x
    simp [Fin.prod_univ_succ]

private lemma w583840 {g : ℕ} {c : ℝ} {τ : w810138.w300491 g}
    (w790116 : (τ.map Complex.im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef)
    (v w z : Fin g → ℝ) (u a b : Fin g → ℂ) (hu : u = fun j => (v j : ℂ))
    (ha : a = fun j => (z j : ℂ)) (hb : b = fun j => (w j : ℂ)) :
    ‖w810138.ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)‖ ≤
      ∏ j, Real.exp (-Real.pi * c * v j ^ 2) := by
  subst hu ha hb
  have w540136 : ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im =
      v ⬝ᵥ (τ.map Complex.im) *ᵥ v := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum, mul_comm]
  have w688553 : ∀ s t : Fin g → ℝ, ((fun j => (s j : ℂ)) ⬝ᵥ fun j => (t j : ℂ)).im = 0 := by
    intro s t; simp [dotProduct, Complex.im_sum]
  have hpos := w790116.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hpos
  rw [w810138.ex, Complex.norm_exp, ← Real.exp_sum, Real.exp_le_exp]
  have w795422 : ∀ X : ℂ, (2 * (Real.pi : ℂ) * Complex.I * X).re = -(2 * Real.pi * X.im) := by
    intro X; simp [Complex.mul_re, Complex.mul_im]
  have hsum : ∑ j, -Real.pi * c * v j ^ 2 = -Real.pi * (c * v ⬝ᵥ v) := by
    simp [dotProduct, Finset.mul_sum, sq, mul_assoc]
  rw [w795422, Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.div_ofNat_im, w688553, w688553,
    w540136, hsum]
  nlinarith [mul_le_mul_of_nonneg_left hpos Real.pi_pos.le]

theorem w810138.w231670.w437418 : w810138.w784697 := by
  intro g y c hc
  have hs : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-Real.pi * c * ((n j : ℝ) + -((y (.inr j) : ℚ) : ℝ)) ^ 2) :=
    w486960 g (fun j m => Real.exp (-Real.pi * c * ((m : ℝ) + -((y (.inr j) : ℚ) : ℝ)) ^ 2))
      (fun _ _ => (Real.exp_pos _).le) fun j => w730622 hc _
  obtain ⟨C, hC⟩ := hs
  refine ⟨C, fun τ _ w790116 => ?_⟩
  unfold w810138.w456816
  refine tsum_of_norm_bounded hC fun n => ?_
  dsimp only
  exact w583840 w790116 (fun j => (n j : ℝ) + -((y (.inr j) : ℚ) : ℝ)) (fun j => ((y (.inl j) : ℚ) : ℝ))
    (fun j => -((y (.inr j) : ℚ) : ℝ)) _ _ _ (by funext j; push_cast; rfl) (by funext j; push_cast; rfl)
    (by funext j; push_cast; rfl)
