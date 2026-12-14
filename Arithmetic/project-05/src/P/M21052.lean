module
public import P.M62941

@[expose] public section

namespace w387988.w206840

open Complex ComplexConjugate w533159

private theorem w783187 {c p q e : ℝ} (h : c ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 ∨ e ≠ 0) :
    (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      {u : ℂ | c * normSq u + p * u.re + q * u.im + e = 0} ⊆ w900622 a' b' c') ∨
    (∃ (u₀ : ℂ) (r : ℝ), 0 < r ∧
      {u : ℂ | c * normSq u + p * u.re + q * u.im + e = 0} ⊆ Metric.sphere u₀ r) ∨
    {u : ℂ | c * normSq u + p * u.re + q * u.im + e = 0}.Subsingleton := by
  by_cases hc : c = 0
  · subst hc
    by_cases hpq : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hpq
      have he : e ≠ 0 := by simpa using h
      refine Or.inr <| Or.inr fun u hu => ?_
      simp [he] at hu
    · refine Or.inl ⟨p, q, -e, not_and_or.1 hpq, fun u hu => ?_⟩
      simp only [Set.mem_ofPred_eq, w900622] at hu ⊢
      linarith
  · set u₀ : ℂ := ⟨-p / (2 * c), -q / (2 * c)⟩
    set R : ℝ := (p ^ 2 + q ^ 2) / (4 * c ^ 2) - e / c
    have key (u : ℂ) (hu : c * normSq u + p * u.re + q * u.im + e = 0) : normSq (u - u₀) = R := by
      have : normSq (u - u₀) - R = (c * normSq u + p * u.re + q * u.im + e) / c := by
        simp only [normSq_apply, sub_re, sub_im, u₀, R]
        field_simp
        ring
      rwa [hu, zero_div, sub_eq_zero] at this
    rcases lt_trichotomy R 0 with hR | hR | hR
    · refine Or.inr <| Or.inr fun u hu => ?_
      exact absurd (key u hu) (by linarith [normSq_nonneg (u - u₀)])
    · refine Or.inr <| Or.inr fun u hu v w573381 => ?_
      have w407711 := key u hu
      have hv₀ := key v w573381
      rw [hR, normSq_eq_zero, sub_eq_zero] at w407711 hv₀
      rw [w407711, hv₀]
    · refine Or.inr <| Or.inl ⟨u₀, √R, Real.sqrt_pos.2 hR, fun u hu => ?_⟩
      rw [Metric.mem_sphere, dist_eq, norm_def, key u hu]

private theorem w799478 {c p q e : ℝ} (h : c ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 ∨ e ≠ 0)
    {u₀ u₁ : ℂ} (w713276 : u₀ ≠ u₁) (h₀ : c * normSq u₀ + p * u₀.re + q * u₀.im + e = 0)
    (h₁ : c * normSq u₁ + p * u₁.re + q * u₁.im + e = 0) :
    ∃ Γ, w750752 Γ ∧
      {u : ℂ | c * normSq u + p * u.re + q * u.im + e = 0} ⊆ Γ := by
  rcases w783187 h with ⟨a', b', c', hab, hL⟩ | ⟨v, r, hr, hC⟩ | hP
  · exact ⟨_, Or.inl ⟨a', b', c', hab, rfl⟩, hL⟩
  · exact ⟨_, Or.inr ⟨v, r, hr, rfl⟩, hC⟩
  · exact absurd (hP h₀ h₁) w713276

theorem w702308 : w140000 := by
  intro α β γ δ u₀ u₁ w713276 huv h₀ h₁
  have w795422 (u : ℂ) (hu : w689432 α β γ δ u (conj u) = 0) :
      α.re * normSq u + (β.re + γ.re) * u.re + (γ.im - β.im) * u.im + δ.re = 0 := by
    rw [w689432, mul_conj] at hu
    have := congrArg re hu
    simp only [add_re, mul_re, ofReal_re, ofReal_im, conj_re, conj_im, zero_re] at this
    linear_combination this
  have w588651 (u : ℂ) (hu : w689432 α β γ δ u (conj u) = 0) :
      α.im * normSq u + (β.im + γ.im) * u.re + (β.re - γ.re) * u.im + δ.im = 0 := by
    rw [w689432, mul_conj] at hu
    have := congrArg im hu
    simp only [add_im, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, zero_im] at this
    linear_combination this
  by_cases hr : α.re ≠ 0 ∨ β.re + γ.re ≠ 0 ∨ γ.im - β.im ≠ 0 ∨ δ.re ≠ 0
  · obtain ⟨Γ, hΓ, hsub⟩ := w799478 hr huv (w795422 _ h₀) (w795422 _ h₁)
    exact ⟨Γ, hΓ, fun u hu ↦ hsub (w795422 u hu)⟩
  · have hi : α.im ≠ 0 ∨ β.im + γ.im ≠ 0 ∨ β.re - γ.re ≠ 0 ∨ δ.im ≠ 0 := by
      by_contra! h0
      simp only [not_or, not_not] at hr
      rcases w713276 with h | h | h | h <;>
        exact h (Complex.ext (by simp only [zero_re]; linarith) (by simp only [zero_im]; linarith))
    obtain ⟨Γ, hΓ, hsub⟩ := w799478 hi huv (w588651 _ h₀) (w588651 _ h₁)
    exact ⟨Γ, hΓ, fun u hu ↦ hsub (w588651 u hu)⟩

end w387988.w206840
