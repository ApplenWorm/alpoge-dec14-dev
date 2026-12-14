import Mathlib
import P.M33870

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

open Complex in
private lemma w838323 {K : Type} [Field K] [NumberField K]
    (c : w043154 K) : Differentiable ℂ (fun s => (c.v368909 s)⁻¹) := by
  have w990265 : (fun s => (c.v368909 s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.w340140.card) * (Gammaℝ (s + 1))⁻¹ ^ c.w340140.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [w043154.v368909, mul_inv, inv_pow]
  rw [w990265]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

open Complex in
private lemma w397253 {K : Type} [Field K] [NumberField K] (c : w043154 K)
    (s : ℂ) (hs : 0 < s.re) : c.v368909 s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold w043154.v368909
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

theorem w850065 (hH : w632576) {K : Type} [Field K]
    [NumberField K] (c : w043154 K) (hc : ¬ c.v137734) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ‖c.w040367 s‖ ≤ B := by
  obtain ⟨⟨ξ, w117084, hξ, w190647⟩, -⟩ := hH K c
  obtain ⟨w512697, -⟩ := w190647 hc
  set g : ℂ → ℂ := fun s => (c.v368909 s)⁻¹ with w697879
  have hgd : Differentiable ℂ g := w838323 c
  set h : ℂ → ℂ := fun s => ξ s * g s with w362091
  have w061861 : Differentiable ℂ h := w117084.mul hgd
  have w420040 : h 1 = 0 := by simp [w362091, w512697]
  set u : ℂ → ℂ := dslope h 1 with w428303
  have hud : Differentiable ℂ u := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 w061861.differentiableOn
  have w955374 : ∀ s, (s - 1) * u s = h s := by
    intro s
    have := sub_smul_dslope_of_zero w420040 s
    simpa [smul_eq_mul] using this
  have hL : ∀ s : ℂ, 1 < s.re → s * c.w040367 s = u s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h1
      have : s = 1 := sub_eq_zero.1 h1
      rw [this] at hs; simp at hs
    have hgf : c.v368909 s * g s = 1 :=
      mul_inv_cancel₀ (w397253 c s (by linarith))
    have key : (s - 1) * (s * c.w040367 s) = (s - 1) * u s := by
      calc (s - 1) * (s * c.w040367 s)
          = s * (s - 1) * c.w040367 s * (c.v368909 s * g s) := by rw [hgf]; ring
        _ = ξ s * g s := by rw [hξ s hs]; ring
        _ = (s - 1) * u s := (w955374 s).symm
    exact mul_left_cancel₀ hs1 key
  have hcont : ContinuousOn (fun t : ℝ => u (t : ℂ)) (Set.Icc 1 2) :=
    (hud.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 w344415 => ?_⟩
  have w795422 : 1 < (s : ℂ).re := by simpa using hs1
  have hmem : s ∈ Set.Icc (1 : ℝ) 2 := ⟨hs1.le, w344415⟩
  have hb : ‖u (s : ℂ)‖ ≤ C := hC s hmem
  have heq := hL s w795422
  have hnorm : ‖(s : ℂ)‖ * ‖c.w040367 s‖ = ‖u (s : ℂ)‖ := by
    rw [← norm_mul, heq]
  have w479585 : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [w479585] at hnorm
  have h0 : 0 ≤ ‖c.w040367 s‖ := norm_nonneg _
  nlinarith

end v043024

end w507089

end v648205
