import Mathlib
set_option autoImplicit false

namespace w249175.P.w750512
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
theorem w321983 (M : Matrix n n ℝ) (z w : n → ℂ) : (star w ⬝ᵥ M.map Complex.ofReal *ᵥ z).im = (fun i => (w i).re) ⬝ᵥ M *ᵥ (fun i => (z i).im) - (fun i => (w i).im) ⬝ᵥ M *ᵥ fun i => (z i).re := by
  simp [dotProduct, mulVec, Complex.im_sum, Complex.re_sum, sub_eq_add_neg, Finset.sum_add_distrib]
theorem w664767 {W : Matrix n n ℂ} (s : W.IsSymm) (p : (W.map Complex.im).PosDef) : ∃ H : Matrix n n ℂ, H.IsHermitian ∧ ∀ a a' b b' : n → ℝ,
    (star (W *ᵥ (fun i => (b i : ℂ)) + fun i => (b' i : ℂ)) ⬝ᵥ H *ᵥ (W *ᵥ (fun i => (a i : ℂ)) + fun i => (a' i : ℂ))).im = 16 * (a ⬝ᵥ b' - a' ⬝ᵥ b) := by
  have r (a a' : n → ℝ) : (fun i => ((W *ᵥ (fun i => (a i : ℂ)) + fun i => (a' i : ℂ)) i).re) = W.map Complex.re *ᵥ a + a' := funext fun i => by simp [mulVec, dotProduct, Complex.re_sum]
  have m (a a' : n → ℝ) : (fun i => ((W *ᵥ (fun i => (a i : ℂ)) + fun i => (a' i : ℂ)) i).im) = W.map Complex.im *ᵥ a := funext fun i => by simp [mulVec, dotProduct, Complex.im_sum]
  have u := (isUnit_iff_isUnit_det _).1 p.isUnit
  have w169351 {M : Matrix n n ℝ} (h : M.IsSymm) (x y : n → ℝ) : M *ᵥ x ⬝ᵥ y = x ⬝ᵥ M *ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq]
  refine ⟨((16 : ℝ) • (W.map Complex.im)⁻¹).map Complex.ofReal, (p.inv.smul (by norm_num : (0 : ℝ) < 16)).isHermitian.map _ fun x => by simp, fun a a' b b' => ?_⟩
  rw [w321983, r, r, m, m, w169351 (s.map _), smul_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ u, mul_nonsing_inv _ u, one_mulVec, one_mulVec,
    dotProduct_smul, dotProduct_smul, add_dotProduct, dotProduct_add, w169351 (s.map _), dotProduct_comm b', dotProduct_comm b a', smul_eq_mul, smul_eq_mul]
  ring
omit [DecidableEq n] in
theorem pull {m : Type} [Fintype m] (H : Matrix n n ℂ) (N : Matrix n m ℂ) (z w : m → ℂ) : star w ⬝ᵥ (Nᴴ * H * N) *ᵥ z = star (N *ᵥ w) ⬝ᵥ H *ᵥ N *ᵥ z := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
theorem v357555 (h t : ℂ) : Complex.exp (Real.pi / 2 * (h + 32 * Complex.I * t)) = Complex.exp (Real.pi / 2 * h) * Complex.exp (Real.pi * Complex.I * ((4 : ℕ) ^ 2 * t)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem e2 (a h l : ℂ) {s : ℝ} (k : h.im = 16 * s) : Complex.exp (Real.pi / 2 * (a + h + starRingEnd ℂ h + l)) * Complex.exp (Real.pi * Complex.I * ((4 : ℕ) ^ 2 * s)) =
    1 * Complex.exp (Real.pi * (h + l / 2)) * Complex.exp (Real.pi / 2 * a) := by
  have := Complex.sub_conj h
  rw [k] at this
  rw [one_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast at this ⊢
  linear_combination (-(Real.pi : ℂ) / 2) * this

end w249175.P.w750512
