module
public import P.M97211

@[expose] public section

namespace w387988

open UpperHalfPlane

theorem w716625 {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n := by
  rw [PeriodPair.G, PeriodPair.G, h]

private theorem w231724 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem w573089 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

private theorem w973969 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro w588651
  set z := L.ω₂ / L.ω₁ with hz
  have h1 := w231724 L
  have hzr : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [w588651]
  have h2 : L.ω₂ = (z.re : ℂ) * L.ω₁ := by
    rw [← hzr, hz, div_mul_cancel₀ _ h1]
  have h3 : z.re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    rw [h2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have := (LinearIndependent.pair_iff.1 L.indep) _ _ h3
  norm_num at this

theorem w487237 (L : PeriodPair) :
    ∃ (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0), L.lattice = (w508455 τ μ hμ).lattice := by
  have h1 := w231724 L
  have h2 := w573089 L
  rcases lt_or_gt_of_ne (w973969 L) with w588651 | w588651
  · have w863614 : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im, neg_div]
      exact neg_pos.2 (div_neg_of_neg_of_pos w588651 (Complex.normSq_pos.2 (div_ne_zero h2 h1)))
    refine ⟨UpperHalfPlane.mk (L.ω₁ / L.ω₂) w863614, L.ω₂, h2, ?_⟩
    simp only [PeriodPair.lattice, w508455, mul_div_cancel₀ _ h2,
      Set.pair_comm L.ω₁ L.ω₂]
  · refine ⟨UpperHalfPlane.mk (L.ω₂ / L.ω₁) w588651, L.ω₁, h1, ?_⟩
    simp only [PeriodPair.lattice, w508455, mul_div_cancel₀ _ h1]

end w387988
