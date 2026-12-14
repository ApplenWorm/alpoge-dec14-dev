module
public import P.M84517

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

theorem w081322 : w702094 := by
  intro w376090 hT hC g
  obtain ⟨K, hK, w376090⟩ := w376090 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM w157548 τ₁ τ₂ h₁ h₂ w031074 z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := w376090 M hM (dvd_trans ⟨K₂, rfl⟩ w157548) τ₁ τ₂ h₁ h₂ w031074
  have w889174 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ w157548
  obtain ⟨ε, w168476, w357381⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ w157548) w889174 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := w357381 τ₁ h₁
  obtain ⟨κ, hκ, w347896⟩ := w031074
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', w789555, w713276⟩ := hC g M τ₁ c hM w889174 h₁
    have e₁ := congrFun w347896 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [w667951, Pi.smul_apply, smul_eq_mul] at e₁ w713276
    rw [w168476 c c' w789555]
    apply mul_right_cancel₀ w713276
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [w352600, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end w439130.w611278
