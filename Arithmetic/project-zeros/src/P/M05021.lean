module

public import P.M41277

@[expose] public section

namespace w920300

open scoped Classical

open Module


theorem w400534 : w564749 := by
  intro G _ _ H ψ
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have inner : ∀ x : G, (∑ g : G, if h : x⁻¹ * g * x ∈ H then (ψ ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0)
      = ∑ h : H, (ψ h : ℂ) := by
    intro x
    let e : G ≃ G := ⟨fun g => x⁻¹ * g * x, fun y => x * y * x⁻¹,
      fun g => by simp [mul_assoc], fun y => by simp [mul_assoc]⟩
    have := Equiv.sum_comp e (fun y => if h : y ∈ H then (ψ ⟨y, h⟩ : ℂ) else 0)
    simp only [e, Equiv.coe_fn_mk] at this
    rw [this, ← Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ H)]
    have h0 : ∑ y : {y // ¬ y ∈ H}, (if h : (y : G) ∈ H then (ψ ⟨y, h⟩ : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => dif_neg y.2
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun y _ => dif_pos y.2
  have hsum : ∑ h : H, (ψ h : ℂ) = if ψ = 1 then (Nat.card H : ℂ) else 0 := by
    split_ifs with h1
    · subst h1
      simp [Nat.card_eq_fintype_card]
    · have w713276 : (Units.coeHom ℂ).comp ψ ≠ 1 := by
        intro h
        apply h1
        ext a
        have := congrArg (fun f => f a) h
        simpa using this
      simpa using sum_hom_units_eq_zero ((Units.coeHom ℂ).comp ψ) w713276
  simp only [w780900, w376962]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum,
    ← Nat.card_eq_fintype_card]
  split_ifs
  · rw [mul_comm (Nat.card G : ℂ), ← mul_assoc ((Nat.card H : ℂ))⁻¹, inv_mul_cancel₀ hH,
      one_mul, inv_mul_cancel₀ hG]
  · simp

end w920300
