import P.M12325
import P.M49271
import P.M69347

namespace w439130.w906888
open E E.w980052 V.w618655 NumberField Module
open w351061 (w719260)

section
variable {B : ℕ → ℕ} (hB : ∀ j, B j ≤ w719260 8 (j + 180))
include hB

theorem w077491 (k : ℕ) : w098372 6 (k + 20) 170 (w487073.w451509.w347205 B k) := by
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → w098372 h (k + 20) 0 j := fun hj =>
    w397003 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), B j ≤ 2 ^ 2 ^ w719260 6 (k + 20 + 160) := fun j hj =>
    (hB j).trans (w834081 8 (by have := Finset.mem_range.1 hj; omega))
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have w728137 : w098372 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show w098372 6 (k + 20) 160 (2 ^ 2 ^ w719260 6 (k + 20 + 160)) from le_rfl)).v558824 hsum
  exact ((((small le_rfl).v994885 (small (h := 5) le_rfl))).add w728137).mono (by decide)

theorem w860806 (g : ℕ) : w487073.w451509.w235124 B g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  refine (w069405 (fun k => ?_) 7 g).trans (w120644 11 5 g)
  refine le_trans (w077491 hB k) (le_trans (w956406 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := w717458 (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega
end

theorem w487073.w451509.w902747.mono {G G' : ℕ → ℕ} (h : w487073.w451509.w902747 G) (le : ∀ g, G g ≤ G' g) :
    w487073.w451509.w902747 G' := by
  have bounded : ∀ {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}, v992012 (G g) H → v992012 (G' g) H := fun hH =>
    ⟨hH.1.trans (le _), hH.2.trans (Nat.pow_le_pow_right two_pos (le _))⟩
  have w336717 : ∀ {σ F : Type} [CommRing F] {g : ℕ} {t : σ → F}, w536890 (G g) t → w536890 (G' g) t :=
    fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, bounded hH, h₁⟩
  have w668957 : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], v088870 (G g) F ≤ v088870 (G' g) F :=
    fun g F _ _ => (w857439 F).2.1 _ _ (le g)
  have rel : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) * v088870 (G g) F ≤ finrank ℚ F * v088870 (G' g) F :=
    fun g F _ _ => mul_le_mul_of_nonneg_left (w668957 g F) (Nat.cast_nonneg _)
  obtain ⟨frames, w290733, w982453, w251863, w342749⟩ := h
  refine ⟨fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ x v h₃ => ?_, fun g σ ν B _ _ _ _ _ _ β ρ h₁ h₂ F _ _ x v h₃ => ?_,
    fun g n h₁ F _ _ x => ?_, fun g n N Φ h₁ h₂ h₃ h₄ F _ _ x h₅ h₆ => ?_,
    fun g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F _ _ y h₅ => ?_⟩
  · exact (frames g σ ν ρ h₁ h₂ F x v h₃).imp w336717 fun h a b ha hb => (h a b ha hb).trans (add_le_add le_rfl (rel g F))
  · exact (w290733 g σ ν B β ρ h₁ h₂ F x v h₃).imp
      (fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, ⟨hH.1, hH.2.1.trans (le g), fun α => (hH.2.2 α).trans (le g)⟩, h₁⟩)
      fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (w982453 g n h₁ F x).imp w336717 fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (w251863 g n N Φ h₁ h₂ h₃ h₄ F x h₅ h₆).imp
      (fun ⟨H, k, h₀, hk, hH, h₁⟩ => ⟨H, k, h₀, hk, bounded hH, h₁⟩) fun h => h.trans (rel g F)
  · exact (w342749 g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F y h₅).imp w336717 fun h => h.trans (add_le_add le_rfl (w668957 g F))

end w439130.w906888
