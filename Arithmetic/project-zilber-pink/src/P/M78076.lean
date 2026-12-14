import Mathlib
import P.M33870
import P.M62015
import P.M08201

namespace v648205
namespace Core
namespace v642739

open Complex Filter Topology Metric

private theorem w936522 (G : ℂ → ℂ) (hG : Differentiable ℂ G) (ρ : ℂ) (n : ℕ)
    (hn : analyticOrderAt G ρ = n) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ z, G z = (z - ρ) ^ n * q z) ∧ q ρ ≠ 0 := by
  classical
  obtain ⟨g₀, w656025, w834240, w000881⟩ := ((hG.analyticAt ρ).analyticOrderAt_eq_natCast).1 hn
  let q : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else G z / (z - ρ) ^ n
  have w840748 : q ρ = g₀ ρ := by simp [q]
  have w076740 : ∀ z, z ≠ ρ → q z = G z / (z - ρ) ^ n := fun z hz => by simp [q, hz]
  have heq : q =ᶠ[𝓝 ρ] g₀ := by
    filter_upwards [w000881] with z hz
    by_cases h : z = ρ
    · rw [h]; exact w840748
    · rw [w076740 z h, hz, smul_eq_mul]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z
    by_cases h : z = ρ
    · rw [h]
      exact (heq.differentiableAt_iff).2 w656025.differentiableAt
    · have w699822 : q =ᶠ[𝓝 z] fun w => G w / (w - ρ) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds h] with w hw
        exact w076740 w hw
      rw [w699822.differentiableAt_iff]
      exact (hG z).div ((differentiableAt_id.sub_const ρ).pow n)
        (pow_ne_zero _ (sub_ne_zero.mpr h))
  · intro z
    by_cases h : z = ρ
    · rw [h, w840748]
      have := w000881.self_of_nhds
      rw [smul_eq_mul] at this
      exact this
    · rw [w076740 z h]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  · rw [w840748]; exact w834240

theorem w137020 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (Z : Finset ℂ) (w512847 : ∀ ρ ∈ Z, F ρ = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
  classical
  have key : ∀ Z : Finset ℂ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact ⟨F, hF, fun s => by simp, fun s hs => ⟨hs, by simp⟩⟩
    | insert σ Z hσ ih =>
      obtain ⟨g, hg, hFg, hg0⟩ := ih
      have w513159 : Differentiable ℂ (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) := by
        fun_prop
      have w365465 : (∏ ρ ∈ Z, (σ - ρ) ^ analyticOrderNatAt F ρ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro ρ hρ
        exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hσ (h ▸ hρ)))
      have w839783 : F = (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g :=
        funext fun s => hFg s
      have w472461 : analyticOrderAt g σ = (analyticOrderNatAt F σ : ℕ∞) := by
        rw [w168694 F hF s₀ h₀ σ]
        conv_rhs => rw [w839783]
        rw [analyticOrderAt_mul (w513159.analyticAt σ) (hg.analyticAt σ),
          ((w513159.analyticAt σ).analyticOrderAt_eq_zero).2 w365465, zero_add]
      obtain ⟨q, hq, hgq, w567282⟩ := w936522 g hg σ _ w472461
      refine ⟨q, hq, fun s => ?_, fun s hs => ?_⟩
      · rw [Finset.prod_insert hσ, hFg s, hgq s]; ring
      · have hgs : g s = 0 := by rw [hgq s, hs, mul_zero]
        obtain ⟨h1, h2⟩ := hg0 s hgs
        refine ⟨h1, ?_⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => w567282 (h ▸ hs), h2⟩
  exact key Z

end v642739
end Core
end v648205
