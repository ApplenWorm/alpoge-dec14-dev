module

public import P.M51632
public import P.M76478
public import P.M55677
public import P.M24581

@[expose] public section

namespace w920300.w930170

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem v490586 (hR : w590000) (hMI : w564749) (D : v478720 (w883580.w761053 M)) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (w826622 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ w684373 ψ * Complex.exp (w258296 (w780900 H ψ) s))
    (γ : ℝ) :
    (analyticOrderNatAt F (1 / 2 + γ * Complex.I) : ℂ) = ∑ g, D.v384309 γ g * w780900 H ψ g := by
  classical
  obtain ⟨E, w426862, w076856, -, -, w214820⟩ := v335278.w701598 hR H ψ
  have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w850081 : ∑ g, w780900 H ψ g = (Fintype.card Gal(M/ℚ) : ℂ) * (w684373 ψ : ℂ) := by
    have h := hMI Gal(M/ℚ) H ψ
    rw [Nat.card_eq_fintype_card] at h
    have he : (w684373 ψ : ℂ) = (Fintype.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, w780900 H ψ g := by
      rw [h]
      by_cases hψ : ψ = 1 <;> simp [w684373, hψ]
    rw [he, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  set b : D.idx → ℂ := fun k => ∑ σ, w780900 H ψ σ * D.coef σ k with hb
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ (n : ℕ) (u X L' : ℂ), u ≠ 0 → X ≠ 0 →
      ((n : ℂ) * u ^ (n - 1) * 1 * X + u ^ n * (X * L')) / (u ^ n * X) = n / u + L' := by
    intro n u X L' hu hX
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, zero_div]
      field_simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have w205586 : ∀ s : ℂ, 1 < s.re →
      F s ≠ 0 ∧ deriv F s / F s = (w684373 ψ : ℂ) / (s - 1) + deriv (w258296 (w780900 H ψ)) s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hL := v335278.w795897 (w780900 H ψ) hs
    have w000881 : F =ᶠ[nhds s] fun t => (t - 1) ^ w684373 ψ * Complex.exp (w258296 (w780900 H ψ) t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) (fun t ht => w826622 t ht)
    have h1 : HasDerivAt (fun t : ℂ => (t - 1) ^ w684373 ψ)
        ((w684373 ψ : ℂ) * (s - 1) ^ (w684373 ψ - 1) * 1) s :=
      ((hasDerivAt_id' s).sub_const 1).pow (w684373 ψ)
    have hG : HasDerivAt (fun t => (t - 1) ^ w684373 ψ * Complex.exp (w258296 (w780900 H ψ) t)) _ s :=
      h1.mul hL.differentiableAt.hasDerivAt.cexp
    have hX : Complex.exp (w258296 (w780900 H ψ) s) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, ?_⟩
    · rw [w826622 s hs]
      exact mul_ne_zero (pow_ne_zero _ hs1) hX
    · rw [w000881.deriv_eq, hG.deriv, w826622 s hs]
      exact key _ _ _ _ hs1 hX
  have hFE : ∀ s : ℂ, 1 < s.re → deriv (F * E) s / (F * E) s =
      ∑ k, b k * (deriv (D.fn k) s / D.fn k s) + (fun _ => (0 : ℂ)) s := by
    intro s hs
    obtain ⟨hF0, w995398⟩ := w205586 s hs
    have w796217 : E s ≠ 0 := w076856 s (by linarith)
    have hsplit : deriv (F * E) s / (F * E) s = deriv F s / F s + deriv E s / E s := by
      rw [deriv_mul (hF s) (w426862 s), Pi.mul_apply]
      field_simp
    have hD : ∀ σ, w806548 σ s = 1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
      fun σ => (D.w930249 σ s hs).tsum_eq
    have hsum := w214820 s hs
    simp only [hD] at hsum
    have h1 : ∑ σ, w780900 H ψ σ * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s)) =
        (∑ σ, w780900 H ψ σ) * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) -
          ∑ k, b k * (deriv (D.fn k) s / D.fn k s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, hb]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hc : ((Fintype.card Gal(M/ℚ) : ℂ) * (w684373 ψ : ℂ)) *
        (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) = (w684373 ψ : ℂ) / (s - 1) := by
      field_simp
    rw [h1, w850081, hc] at hsum
    rw [hsplit, w995398]
    linear_combination hsum
  have hz : (0 : ℝ) < (1 / 2 + γ * Complex.I : ℂ).re := by simp
  have w472461 := w275133 (F * E) D.fn b (fun _ => 0) (hF.mul w426862) D.w112260
    (differentiableOn_const 0)
    (fun s hs => mul_ne_zero (w205586 s hs).1 (w076856 s (by linarith)))
    (fun k s hs => D.w566979 k s (by linarith)) hFE _ hz
  have w686179 : AnalyticAt ℂ E (1 / 2 + γ * Complex.I) := w426862.analyticAt _
  have hFa : AnalyticAt ℂ F (1 / 2 + γ * Complex.I) := hF.analyticAt _
  have hmul : analyticOrderNatAt (F * E) (1 / 2 + γ * Complex.I) =
      analyticOrderNatAt F (1 / 2 + γ * Complex.I) := by
    simp only [analyticOrderNatAt, analyticOrderAt_mul hFa w686179,
      w686179.analyticOrderAt_eq_zero.mpr (w076856 _ hz), add_zero]
  rw [← hmul, w472461]
  simp only [hb, v478720.v384309, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => by ring

end w920300.w930170
