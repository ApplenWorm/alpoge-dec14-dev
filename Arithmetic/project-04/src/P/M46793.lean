import P.M61363

noncomputable section

open Metric Set Complex
open scoped ContDiff

namespace w439130.w772194.w238970

private lemma w235385 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ)
    (y v : E) (t : ℝ) : w292380 f y (t • v) = t ^ 2 * w292380 f y v := by
  unfold w292380
  have h : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  rw [h]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma w066976 {n : ℕ} {c : ℝ} (hc : 0 < c) {f : v506607 n → ℝ}
    {y : v506607 n} (hd : w214759 c f y) (v : v506607 n) : 0 ≤ w292380 f y v := by
  by_contra hneg
  push Not at hneg
  set L := w292380 f y v with w842274
  have w573381 : v ≠ 0 := by
    rintro rfl
    simp [L, w292380] at hneg
  obtain ⟨j₀, w095346⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact w573381 (funext h)
  set S₀ := ∑ j ∈ Finset.univ.erase j₀, w292380 f y ((1 : Matrix (Fin n) (Fin n) ℂ) j)
  set a := ‖v j₀‖ ^ 2 with w112074
  have ha : 0 < a := by positivity
  have hL' : 0 < -L := by linarith
  set T : ℝ := 2 / (c * a) + (|S₀| + n + 1) / (-L) + 1 with hT
  have hA : 0 ≤ 2 / (c * a) := by positivity
  have hB : 0 ≤ (|S₀| + n + 1) / (-L) := by positivity
  have w404670 : 0 ≤ T := by linarith
  set t := Real.sqrt T
  have w342257 : t ^ 2 = T := Real.sq_sqrt w404670
  set M : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).updateRow j₀ ((t : ℂ) • v)
  have w557112 : M.det = t * v j₀ := by
    have hv' : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℂ) k) = v := by
      ext i
      simp [Matrix.one_apply, Finset.sum_apply]
    simp only [M]
    rw [Matrix.det_updateRow_smul]
    conv_lhs => rw [← hv']
    rw [Matrix.det_updateRow_sum]
    simp
  have hsum : ∑ j, w292380 f y (M j) = t ^ 2 * L + S₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h1 : M j₀ = (t : ℂ) • v := by simp [M]
    have h2 : ∀ j ∈ Finset.univ.erase j₀, M j = (1 : Matrix (Fin n) (Fin n) ℂ) j := by
      intro j hj
      simp [M, Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j hj]), h1]
    have h3 : ((t : ℂ) • v) = t • v := by
      ext i
      simp
    rw [h3, w235385]
  have w619423 : 1 < c * ‖M.det‖ ^ 2 := by
    rw [w557112, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, w342257, ← w112074]
    have h2 : 2 / (c * a) * (c * a) = 2 := by field_simp
    have hca : 0 < c * a := by positivity
    have : 2 / (c * a) * (c * a) ≤ T * (c * a) := mul_le_mul_of_nonneg_right (by linarith) hca.le
    nlinarith
  have w112245 := hd M w619423
  rw [hsum, w342257] at w112245
  have w762939 : T * L ≤ -(|S₀| + n + 1) := by
    have h4 := mul_le_mul_of_nonneg_right (show (|S₀| + n + 1) / (-L) ≤ T by linarith) hL'.le
    rw [div_mul_cancel₀ _ hL'.ne'] at h4
    linarith
  have := le_abs_self S₀
  linarith

theorem w957922 (hP : w743135) {n : ℕ} {Ω : Set (v506607 n)} {w : v506607 n → ℝ} {c : ℝ}
    (w976298 : IsOpen Ω) (hw : w668776 Ω w) (hc : 0 < c) (hd : w171915 Ω c w) : w735272 Ω w := by
  refine (hP n Ω w w976298 hw).1 ?_
  intro y hy ψ hψ hmax v
  exact w066976 hc (hd y hy ψ hψ hmax) v

end w439130.w772194.w238970
