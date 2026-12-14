module

public import P.M71103
public import P.M47483

@[expose] public section

noncomputable section

namespace w920300.w196431.w543356

open w357961 w357961.w903466 w357961.w080701

theorem w715216 {𝔏 : Type*} [w694147 𝔏] {x y : w560912 𝔏} {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hx : w032032 x ρ) (hy : y.v463997 = 0) (hc : ∀ a, w530770 y (w560912.v777704 (x.step a)).w219048 ≤ c) :
    w530770 y x ≤ 2 * ρ * c := by
  have w167635 : ∀ a, w530770 (w560912.v777704 (x.step a)) y ≤ c := by
    intro a
    have h1 := hc a
    rw [w560912.w219048, w560912.w744319, hy, mul_zero, add_zero] at h1
    rwa [w044525]
  rw [w044525, w560912.w727992 hρ hx.1 hx.2 y, hy, mul_zero, zero_add]
  have hle : (-ρ) ≤ ρ := by linarith
  calc ∫ a in -ρ..ρ, w530770 (w560912.v777704 (x.step a)) y ≤ ∫ _a in -ρ..ρ, c :=
        intervalIntegral.integral_mono_on hle (w560912.w864124 x y (-ρ) ρ)
          intervalIntegrable_const fun a _ => w167635 a
    _ = 2 * ρ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end w920300.w196431.w543356
