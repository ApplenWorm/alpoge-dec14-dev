import P.M08075

noncomputable section

namespace w439130.w165611

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem w310208 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ δ * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = δ := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w247009.v229450 (f : w247009 F δ) (a : F) (x : Fin 2 → F) :
    f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [w247009.lift, Pi.smul_apply, smul_eq_mul]
  exact w310208 (f.homogeneous e) a x

private theorem w247009.w395634 (f : w247009 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ (δ ^ n) • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f.v229450, ← pow_mul, pow_succ]

private theorem w299321 (b c : F) (u v : Fin 2 → F) :
    v095923 (b • u) (c • v) = b * c * v095923 u v := by
  simp only [v095923, Pi.smul_apply, smul_eq_mul]
  ring

theorem w512681 : w933987 := by
  intro F _ δ f a x ha
  have key : ∀ i j : ℕ, v095923 (f.lift^[i] (a • x)) (f.lift^[j] (a • x)) = 0 ↔
      v095923 (f.lift^[i] x) (f.lift^[j] x) = 0 := by
    intro i j
    rw [f.w395634, f.w395634, w299321]
    simp [ha]
  simp only [w247009.w504043, key, smul_ne_zero_iff_right ha]
end w439130.w165611
