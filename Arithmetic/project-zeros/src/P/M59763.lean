module
public import P.M81457

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.w993584
open w357961 w357961.w080701 w903466 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w464261 (s : OnePoint K) (θ ε : ℝ≥0) (w965683 : 0 < θ) (w663229 : θ < 1) (hε : 0 < ε) {m o w165681 : ℝ}
    {z₀ y : M.F} {ζ : w250134 p M}
    (h1 : m / θ - o ≤ w628217.v748064 s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * w225675 y ^ 2 - o ≤ w628217.v748064 s ((ε / (1 - θ)) • y) ζ)
    (h3 : w530770 z₀ y ≤ m) (h4 : dist (ζ.v892529 s) y ≤ w165681) :
    ε * w225675 y ^ 2 - o - w225675 z₀ * w165681 ≤ w628217.v748064 s (z₀ ⊞₂ ε • y) ζ - w628217.v748064 s z₀ ζ := by
  have w345045 : (θ : ℝ) < 1 := by exact_mod_cast w663229
  have w762191 : (0 : ℝ) < θ := by exact_mod_cast w965683
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub w663229.le
  have w713276 : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have w702938 : v767560.w281695 (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [w903466.w918220 _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ w965683.ne',
      mul_div_cancel₀ _ w713276, one_smul]
  have hcon := w628217.w508263 (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [w702938] at hcon
  have w423081 := w628217.w863831 (ξ := ζ) (s := s) (z := z₀)
  have hlip := w903466.w000746 z₀ (ζ.v892529 s) y
  have w760735 : w225675 z₀ * dist (ζ.v892529 s) y ≤ w225675 z₀ * w165681 :=
    mul_le_mul_of_nonneg_left h4 (w903466.w603083 z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * w225675 y ^ 2 - o) = ε * w225675 y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have w456038 := mul_le_mul_of_nonneg_left h1 w762191.le
  have w475049 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at w456038
  rw [e2] at w475049
  linarith

end w883580.Field.w993584
