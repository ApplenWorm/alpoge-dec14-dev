module
public import P.M15040
public import P.M06540
public import P.M71260

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w486193 (c γ : ℕ) (hE : w197177 c γ) (hC : w607880)
    (hS : w319051) : w307506 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W p hΔ w672386 hp hp'
  by_contra w619423
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨-, w715732, hM2, w657095⟩ := w745493 hd hκ₁ hκ ha hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have w774704 := w934489 hC F κ a hκ₁ hκ ha habc (w420111 W) p hp w657095
    (hS F W (Classical.arbitrary _) p _ hΔ (w672386 _) hp w715732 hM hM2 w619423)
  have hh : 0 ≤ ht (w420111 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + a) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  have hlt := w887408 hd hκ₁ hκ ha hh hp' (by linarith)
  have hle := hE F W p hΔ w672386 hp w619423
  linarith

theorem w052216 (c γ : ℕ) (hE : w197177 c γ)
    (hCE : w971655 c γ) (hR : w054014) (hC : w607880)
    (hS : w319051)
    (w095606 : w613970) (w859525 : w739601) (w668883 : w081749) :
    w636133 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W₁ W₂ p hΔ₁ w214667 hp hp' hcong
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨w550075, w715732, hM2, w657095⟩ := w745493 hd hκ₁ hκ ha hp'
  by_cases hnl : w169197 W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have w774704 := w357482 hR F κ a hκ₁ hκ ha habc (w420111 W₁) (w420111 W₂) p hp w657095
      (w095606 F W₁ W₂ p _ hΔ₁ w214667 hnl hp w715732 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (w420111 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (w420111 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hlt := w887408 hd hκ₁ hκ ha (add_nonneg hh₁ hh₂) hp' (by linarith)
    have hle := hCE F W₁ W₂ p hΔ₁ w214667 hp hnl hcong
    rw [add_assoc] at hle
    linarith
  · exact w668883 F W₁ W₂ hΔ₁ w214667 (w859525 F W₁ W₂ p hΔ₁ w214667 hp w550075 hcong hnl fun w672386 ↦
      w486193 c γ hE hC hS F κ a hκ₁ hκ ha habc W₁ p hΔ₁ w672386 hp hp')

end w387988
