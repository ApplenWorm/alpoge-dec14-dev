import P.M62437

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w296351

theorem w321580 {f : ℂ[X]} {s : ℂ} (hs : s ≠ 0) {d : ℕ} {w : Fin d → ℂ}
    (h : f.comp (C s * X) = C (s ^ d) * ∏ i, (X - C (w i))) : f = ∏ i, (X - C (s * w i)) := by
  refine Polynomial.funext fun x => ?_
  have h1 := congrArg (eval (x / s)) h
  simp only [eval_comp, eval_mul, eval_C, eval_X, eval_prod, eval_sub, mul_div_cancel₀ x hs] at h1 ⊢
  rw [h1, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_sub, mul_div_cancel₀ x hs]

theorem w329814 {f : ℤ[X]} {d : ℕ} {α : Fin d → ℂ} (h : f.map (algebraMap ℤ ℂ) = ∏ i, (X - C (α i))) :
    f.Monic ∧ (∀ i, α i ∈ f.rootSet ℂ) ∧ ((∀ i, α i ≠ 0) → f.coeff 0 ≠ 0) := by
  have hm : f.Monic := monic_of_injective (algebraMap ℤ ℂ).injective_int
    (h ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
  refine ⟨hm, fun i => ?_, fun h0 h1 => ?_⟩
  · rw [hm.mem_rootSet, ← eval_map_algebraMap, h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · have h2 := congrArg (eval 0) h
    rw [← coeff_zero_eq_eval_zero, coeff_map, h1, map_zero, eval_prod, eq_comm, Finset.prod_eq_zero_iff] at h2
    obtain ⟨i, -, hi⟩ := h2
    exact h0 i (by simpa using hi)

theorem w329466 {D : ℤ} {d : ℕ} {w : Fin d → ℂ}
    (h : algebraMap ℤ ℂ D = ∏ i, ∏ j ∈ Finset.Ioi i, ((√2 : ℝ) * w i - (√2 : ℝ) * w j) ^ 2) :
    |(D : ℝ)| = (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 := by
  rw [← Complex.norm_intCast, ← eq_intCast (algebraMap ℤ ℂ), h, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← mul_sub, norm_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]

end w296351

theorem w028087 : w768033 := by
  intro w350140 w099030 hroots hint e he
  obtain ⟨B₁, hB₁, h₁⟩ := w099030 e he
  obtain ⟨B₂, hB₂, h₂⟩ := hroots e he
  obtain ⟨B₃, w028606, h₃⟩ := hint e
  set c : ℝ := ∏ i : Fin (2 * e + 1), ∏ _j ∈ Finset.Ioi i, (2 : ℝ) with hc
  have hc1 : 1 ≤ c := Finset.one_le_prod₀ fun _ _ => Finset.one_le_prod₀ fun _ _ => one_le_two
  have hBc : B₁ ≤ B₁ * c := le_mul_of_one_le_right (by linarith) hc1
  refine ⟨B₁ * c + B₂ + B₃, by linarith, fun M => ?_⟩
  obtain ⟨t, f, ht, hsize, hf⟩ := h₃ (max M (max B₁ B₂))
  simp only [max_le_iff] at ht
  obtain ⟨w, hw, w800715, w974735⟩ := h₁ t ht.2.1
  obtain ⟨hw0, i, j, hi, hj⟩ := h₂ t w ht.2.2 hw
  have hs1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have w428092 : f.map (algebraMap ℤ ℂ) = _ := w296351.w321580 hs (hw ▸ hf)
  obtain ⟨hm, hmem, hcoeff⟩ := w296351.w329814 w428092
  obtain ⟨w795580, hD⟩ := w350140 ℤ ℂ f _ _ hm.ne_zero (w421831 hm w428092)
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hD
  have habs := w296351.w329466 hD
  rw [← hc] at habs
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2
  have hP : 0 ≤ P := by positivity
  have w846707 : 0 ≤ t := by linarith [ht.2.1]
  have hnorm : ∀ k, ‖((√2 : ℝ) : ℂ) * w k‖ = √2 * ‖w k‖ := fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨t, f, ht.1, hm, w795580, hcoeff fun k => mul_ne_zero hs (hw0 k), hsize.trans ?_, w800715.trans ?_, ?_, _, hmem i,
    _, hmem j, hi.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) w846707
  · rw [habs]
    exact mul_le_mul (by linarith) (le_mul_of_one_le_left hP hc1) hP (by linarith)
  · calc _ ≤ c * (B₁ * t) := habs ▸ mul_le_mul_of_nonneg_left w974735 (by linarith)
      _ = B₁ * c * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) w846707
  · rw [hnorm]
    exact mul_le_mul (by linarith) (le_mul_of_one_le_left (norm_nonneg _) hs1) (norm_nonneg _) (by linarith)
  · rw [hnorm, hnorm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hj (by positivity)

end w439130.w705092.w564828
