import Mathlib
set_option autoImplicit false

namespace w249175.P.v174850
open Matrix
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n] {H H' : Matrix n n ℂ}

omit [DecidableEq n] in
theorem w645499 (H : Matrix n n ℂ) (z w : n → ℂ) : (star w ⬝ᵥ H *ᵥ (Complex.I • z)).im = (star w ⬝ᵥ H *ᵥ z).re := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im]

theorem ext (h : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = (star w ⬝ᵥ H' *ᵥ z).im) : H = H' := Matrix.ext fun i j => by
  simpa using Complex.ext ((w645499 H (Pi.single j 1) (Pi.single i 1)).symm.trans ((h _ _).trans (w645499 H' _ _))) (h _ _)

omit [DecidableEq n] in
theorem v957874 (k : ℕ) (H H' : Matrix n n ℂ) (z w : n → ℂ) : (star w ⬝ᵥ (k • H) *ᵥ z).im = k * (star w ⬝ᵥ H *ᵥ z).im ∧
    (star w ⬝ᵥ (k • H - H') *ᵥ z).im = k * (star w ⬝ᵥ H *ᵥ z).im - (star w ⬝ᵥ H' *ᵥ z).im := by
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, Complex.sub_im]
  simp

omit [DecidableEq n] in
theorem v592540 (k : ℕ) (p : H.PosSemidef) (d : ∀ z, H *ᵥ z = 0 → z = 0) (q : H'.IsHermitian)
    (l : ∀ z, (star z ⬝ᵥ H' *ᵥ (Complex.I • z)).im ≤ k * (star z ⬝ᵥ H *ᵥ (Complex.I • z)).im) : ((k + 1) • H - H').PosDef := by
  have h : ((k + 1) • H - H').IsHermitian := IsHermitian.sub (by rw [IsHermitian, conjTranspose_nsmul, p.isHermitian.eq]) q
  refine .of_dotProduct_mulVec_pos h fun z z0 => Complex.pos_iff.2 ⟨?_, (h.im_star_dotProduct_mulVec_self z).symm⟩
  have a := (Complex.pos_iff.1 ((p.dotProduct_mulVec_nonneg z).lt_of_ne fun e => z0 (d z (p.dotProduct_mulVec_zero_iff.1 e.symm)))).1
  have := l z
  rw [← w645499] at a ⊢
  rw [(v957874 _ _ _ _ _).2]
  push_cast
  linarith

end w249175.P.v174850
