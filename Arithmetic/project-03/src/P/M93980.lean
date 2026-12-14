module
public import P.M52356

@[expose] public section

namespace w387988.w623502

open Complex ComplexConjugate EuclideanGeometry

private theorem w635379 {A p q e : ℝ}
    (h : A ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 ∨ e ≠ 0) :
    Collinear ℝ {w : ℂ | A * normSq w + p * w.re + q * w.im + e = 0} ∨
      Cospherical {w : ℂ | A * normSq w + p * w.re + q * w.im + e = 0} := by
  by_cases hA : A = 0
  · subst hA
    by_cases hpq : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hpq
      have he : e ≠ 0 := by simpa using h
      refine Or.inr ⟨0, 0, fun w hw ↦ absurd ?_ he⟩
      simpa using hw
    · have hN : p ^ 2 + q ^ 2 ≠ 0 := by
        contrapose! hpq
        exact ⟨by nlinarith, by nlinarith⟩
      refine Or.inl (collinear_iff_exists_forall_eq_smul_vadd _ |>.2
        ⟨⟨-e * p / (p ^ 2 + q ^ 2), -e * q / (p ^ 2 + q ^ 2)⟩, ⟨-q, p⟩, fun w hw ↦
          ⟨(p * w.im - q * w.re) / (p ^ 2 + q ^ 2), ?_⟩⟩)
      simp only [Set.mem_ofPred_eq, zero_mul, zero_add] at hw
      apply Complex.ext
      · simp only [vadd_eq_add, add_re, smul_re, smul_eq_mul]
        field_simp
        linear_combination p * hw
      · simp only [vadd_eq_add, add_im, smul_im, smul_eq_mul]
        field_simp
        linear_combination q * hw
  · set w₀ : ℂ := ⟨-p / (2 * A), -q / (2 * A)⟩
    set R : ℝ := (p ^ 2 + q ^ 2) / (4 * A ^ 2) - e / A
    refine Or.inr ⟨w₀, √R, fun w hw ↦ ?_⟩
    have key : normSq (w - w₀) - R = (A * normSq w + p * w.re + q * w.im + e) / A := by
      simp only [normSq_apply, sub_re, sub_im, w₀, R]
      field_simp
      ring
    rw [hw, zero_div, sub_eq_zero] at key
    rw [dist_eq, norm_def, key]

private theorem w206329 {s : Set ℂ} {α : ℂ} (hα : α ≠ 0) (β : ℂ)
    (hs : Collinear ℝ s ∨ Cospherical s) :
    Collinear ℝ ((fun z ↦ α * z + β) ⁻¹' s) ∨ Cospherical ((fun z ↦ α * z + β) ⁻¹' s) := by
  rcases hs with hs | ⟨w₀, r, hs⟩
  · obtain ⟨p₀, v, w573381⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hs
    refine Or.inl ((collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨(p₀ - β) / α, v / α, fun z hz ↦ ?_⟩)
    obtain ⟨t, ht⟩ := w573381 _ hz
    refine ⟨t, ?_⟩
    simp only [vadd_eq_add, real_smul] at ht ⊢
    field_simp
    linear_combination ht
  · refine Or.inr ⟨(w₀ - β) / α, r / ‖α‖, fun z hz ↦ ?_⟩
    have hz' : α * z + β - w₀ = α * (z - (w₀ - β) / α) := by
      field_simp
      ring
    have hd := hs _ hz
    rw [dist_eq, hz', norm_mul] at hd
    rw [dist_eq, ← hd, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hα)]

theorem w257229 : w790145 := by
  intro α β a b c d T hα w713276 hT
  have w795422 (w : ℂ) (hw : a * w * conj w + b * w + c * conj w + d = 0) :
      a.re * normSq w + (b.re + c.re) * w.re + (c.im - b.im) * w.im + d.re = 0 := by
    rw [mul_assoc, mul_conj] at hw
    have := congrArg re hw
    simp only [add_re, mul_re, ofReal_re, ofReal_im, conj_re, conj_im, zero_re] at this
    linear_combination this
  have w588651 (w : ℂ) (hw : a * w * conj w + b * w + c * conj w + d = 0) :
      a.im * normSq w + (b.im + c.im) * w.re + (b.re - c.re) * w.im + d.im = 0 := by
    rw [mul_assoc, mul_conj] at hw
    have := congrArg im hw
    simp only [add_im, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, zero_im] at this
    linear_combination this
  by_cases hr : a.re ≠ 0 ∨ b.re + c.re ≠ 0 ∨ c.im - b.im ≠ 0 ∨ d.re ≠ 0
  · exact (w206329 hα β (w635379 hr)).imp
      (·.subset fun z hz ↦ w795422 _ (hT z hz)) (·.subset fun z hz ↦ w795422 _ (hT z hz))
  · have hi : a.im ≠ 0 ∨ b.im + c.im ≠ 0 ∨ b.re - c.re ≠ 0 ∨ d.im ≠ 0 := by
      by_contra! h0
      simp only [not_or, not_not] at hr
      refine w713276 ?_
      simp only [Prod.mk.injEq]
      refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
        simp only [zero_re, zero_im] <;> linarith
    exact (w206329 hα β (w635379 hi)).imp
      (·.subset fun z hz ↦ w588651 _ (hT z hz)) (·.subset fun z hz ↦ w588651 _ (hT z hz))

end w387988.w623502
