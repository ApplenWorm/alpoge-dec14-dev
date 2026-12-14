module

public import P.M64843

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem w685783 {φ : (L ≃ₐ[K] L) → ℂ} {m : ℕ} {f g : ℂ → ℂ} (hf : w064071 φ m f)
    (hg : w064071 φ m g) : f = g := by
  have hU : ∀ᶠ s in nhds (2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1 : ℝ) < (2 : ℂ).re; norm_num)
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.1.analyticAt z)
    (fun z _ => hg.1.analyticAt z) (hU.mono fun s hs => (hf.2 s hs).trans (hg.2 s hs).symm)

theorem v796581 {φ : (L ≃ₐ[K] L) → ℂ} {m : ℕ} {f : ℂ → ℂ} (hf : w064071 φ m f)
    (s₀ : ℂ) : analyticOrderAt f s₀ ≠ ⊤ := by
  have h2 : f 2 ≠ 0 := by
    rw [hf.2 2 (by norm_num)]
    exact mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (by norm_num))
  have h2t : analyticOrderAt f 2 ≠ ⊤ := fun h => h2 (analyticOrderAt_eq_top.1 h).self_of_nhds
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ)
    (fun z _ => hf.1.analyticAt z) isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _) h2t

end

end w920300.w842245
