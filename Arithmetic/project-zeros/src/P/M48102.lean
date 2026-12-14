import Mathlib
import P.M33870
import P.M20871

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma w838323 (c : w043154 K) :
    Differentiable ℂ (fun s => (c.v368909 s)⁻¹) := by
  have w990265 : (fun s => (c.v368909 s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.w340140.card) * (Gammaℝ (s + 1))⁻¹ ^ c.w340140.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [w043154.v368909, mul_inv, inv_pow]
  rw [w990265]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

private lemma w397253 (c : w043154 K) (s : ℂ)
    (hs : 0 < s.re) : c.v368909 s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold w043154.v368909
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

open scoped Classical in
theorem w434814 (hhk : w632576) (c : w043154 K) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → f s = (if c.v137734 then s - 1 else 1) * c.w040367 s := by
  obtain ⟨⟨ξ, w117084, hξ, w190647⟩, ⟨f₀, w751293, w591183, -⟩⟩ := hhk K c
  by_cases hc : c.v137734
  · refine ⟨f₀, w751293, fun s hs => ?_⟩
    simp only [hc, ↓reduceIte]
    exact w591183 s hs
  · obtain ⟨w512697, w218222⟩ := w190647 hc
    set g : ℂ → ℂ := fun s => (c.v368909 s)⁻¹ with w697879
    have hgd : Differentiable ℂ g := w838323 c
    set h : ℂ → ℂ := fun s => ξ s * g s with w362091
    have w061861 : Differentiable ℂ h := w117084.mul hgd
    have w767044 : h 0 = 0 := by simp [w362091, w218222]
    have w420040 : h 1 = 0 := by simp [w362091, w512697]
    set u : ℂ → ℂ := dslope h 0 with w428303
    have hud : Differentiable ℂ u := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 w061861.differentiableOn
    have w955374 : ∀ s, s * u s = h s := by
      intro s
      have := sub_smul_dslope_of_zero w767044 s
      simpa [smul_eq_mul] using this
    have hu1 : u 1 = 0 := by
      rw [w428303, dslope_of_ne _ one_ne_zero, slope_def_field, w420040, w767044]
      simp
    refine ⟨dslope u 1, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hud.differentiableOn
    · intro s hs
      simp only [hc, ↓reduceIte, one_mul]
      have hΛ : (s - 1) * dslope u 1 s = u s := by
        have := sub_smul_dslope_of_zero hu1 s
        simpa [smul_eq_mul] using this
      have hs0 : s ≠ 0 := by
        intro h0; rw [h0] at hs; simp at hs; linarith
      have hs1 : s - 1 ≠ 0 := by
        intro h1
        have : s = 1 := sub_eq_zero.1 h1
        rw [this] at hs; simp at hs
      have hgf : c.v368909 s * g s = 1 :=
        mul_inv_cancel₀ (w397253 c s (by linarith))
      have key : s * (s - 1) * dslope u 1 s = s * (s - 1) * c.w040367 s := by
        calc s * (s - 1) * dslope u 1 s = s * u s := by rw [← hΛ]; ring
          _ = h s := w955374 s
          _ = ξ s * g s := rfl
          _ = s * (s - 1) * c.w040367 s * (c.v368909     s * g s) := by rw [hξ s hs]; ring
          _ = s * (s - 1) * c.w040367 s := by rw [hgf, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) key

end

end v648205.w538264
