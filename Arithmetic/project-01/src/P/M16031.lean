import P.M47487
import P.M15770

set_option autoImplicit false
noncomputable section
open Complex
namespace w675311.w776185

theorem w458461 : w306521 → w451153 → w143577 → w586196 := by
  intro ga _ dl n V _ _ _ G f τ y hτ hf
  let ap : E n → (E n →L[ℝ] V) →ₗ[ℂ] V := fun x => ⟨⟨fun L => L x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (E n →L[ℝ] V) →ₗ[ℂ] V, ∀ f y, G.w544493 f y = D (fderiv ℝ f y) :=
    ⟨∑ j, (G.a j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) - I • ap (Pi.single j I))) +
      ∑ j, (G.b j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) + I • ap (Pi.single j I))), fun f y => by
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl⟩
  rw [hD, hD]
  exact v297605.v284890 D G.e G.Γ G.w819849 G.cyc G.w586915 G.w076431 (ga n V G).2.2.1
    (fun f y hf φ hφ => by simpa only [hD] using (dl n V G f y hf).2.2.2.2.2.2.2.2.2.1 φ hφ) hτ hf

end w675311.w776185
