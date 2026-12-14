module
public import P.M64584

@[expose] public section

namespace w387988.w875162.w683573

open Real

private lemma w495606 {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (n j : ℕ) :
    ‖(r : ℂ) * Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ ≤ 1 := by
  have h : ‖Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * Complex.I * (j : ℕ) / n : ℂ).re = 0 := by
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  linarith

theorem w304766 : w417892 := by
  intro w293191 w840653 Φ Y M ε r n₁ n₂ hn₁ hY hn₂ hr0 hr w527237 w863677 w147258 w851784 t s ht hs
  have w870414 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁.pos
  have htY : |t.im| ≤ Y := by
    refine ht.trans (le_trans ?_ hY)
    rw [div_le_one (by linarith)]
    exact w870414
  refine w840653 (Φ t) r M _ n₂ hn₂ hr0 hr (w863677 t htY) (fun s hs => (w147258 t s htY hs).2) ?_ s hs
  intro j hj
  have hsj := w495606 hr0 hr n₂ j
  exact w293191 (fun t => Φ t _) Y M ε n₁ hn₁ hY (w527237 _ hsj) (fun t ht => w147258 t _ ht hsj)
    (fun i hi => w851784 i hi j hj) t ht

end w387988.w875162.w683573
