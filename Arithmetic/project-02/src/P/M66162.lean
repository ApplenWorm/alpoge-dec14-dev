import P.M14858
import P.M54676
import P.M44677

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w295468 : w999502 := by
  intro hA hPa hLP w114902 hC L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b w hw hwu q hq
  obtain ⟨lift, θ, hθ, -⟩ := hPa Ω F C.X
  obtain ⟨d0, -, w793675⟩ := hC L Ω t hb C.N b d₀ hs.w578634.1 hs.w578634.2 w hw hwu
  have hu := ((hA.mean L Ω t hb).w405995 C.N b).1
  have w579066 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, w299637] at hwu
    exact hu.ne hwu
  have w247127 : b.1 w < 1 := (w607921 ((Valuation.ne_zero_iff _).2 w579066)).1 (hwu ▸ hu)
  have key : ∀ δ : Derivation ℤ Ω Ω, ((∀ c, b.1 (δ c) ≤ b.1 c) ∨ (C.w767388 b ∧ (∀ c, δ (algebraMap L Ω c) = 0) ∧
      ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (δ c) ≤ 1)) → b.1 (θ δ ⟨q, hq⟩) ≤ C.ν 2 b q := fun δ h => by
    obtain ⟨α, ⟨hα, -⟩, -⟩ := lift δ 0
    rw [← hθ δ α hα]
    exact hLP L Ω F t hb hg C b δ α hα h q hq
  have e0 : w076561 C.X a₀ q = θ d₀ ⟨q, hq⟩ := hθ d₀ a₀ hs.lift.1 ⟨q, hq⟩
  rw [e0]
  refine ⟨?_, fun i => ?_⟩
  · split_ifs with hG
    · simpa using key ((1 / d₀ w) • d₀) (.inr ⟨hG, fun c => by simp [hs.w578634.2], fun c hc h => by
        rw [Derivation.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, map_div₀]
        exact div_le_one_of_le₀ (w793675 c hc h) zero_le⟩)
    · simpa using key ((w / d₀ w) • d₀) (.inl (w114902 L Ω t hb b _ w (fun c => ⟨0, by simp [hs.w578634.2]⟩) w579066 w247127
        (by rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ d0])).1)
  · rw [show w076561 C.X (a i) q = θ (d i) ⟨q, hq⟩ from hθ _ _ (hs.lift.2 i) ⟨q, hq⟩]
    simpa using key (d i - (d i w / d₀ w) • d₀) (.inl (w114902 L Ω t hb b _ w (fun c => by
      simpa [hs.w578634.2] using (hs.w023256 i).2 c) w579066 w247127 (by simp [d0])).1)

end w439130.w902588.w526801
