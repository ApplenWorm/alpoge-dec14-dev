module
public import P.M46644

public section

namespace w387988.w875162.w457474

open w351061 Real Module Matrix Complex
open scoped Classical

namespace w660427

theorem w965747 {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    w859511 (c • w) = w859511 w := by
  ext a
  change (∃ s : ZMod p, (c • w) ᵥ* a = s • (c • w)) ↔ ∃ s : ZMod p, w ᵥ* a = s • w
  simp only [Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h := congrArg (fun v => c⁻¹ • v) hs
    simpa [smul_smul, smul_comm s c, ← mul_assoc, inv_mul_cancel₀ hc] using h
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem w885393 (p : ℕ) :
    (fun i => (((![1, 0] : Fin 2 → ℤ) i : ℤ) : ZMod p)) = w022217 p := by
  funext i
  fin_cases i <;> simp [w022217]

theorem w433685 (q P d : ℝ) (hq : 2 ≤ q) (hP : 0 ≤ P) (hd : 5 * P ≤ d) :
    q ^ 4 * (180 * P) ^ 2 ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 := by
  have h5 : (5 * P) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have hP2 : 0 ≤ q ^ 3 * P ^ 2 := by positivity
  have key : q ^ 3 * P ^ 2 * (32400 * q) ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hP2
  calc q ^ 4 * (180 * P) ^ 2 = q ^ 3 * P ^ 2 * (32400 * q) := by ring
    _ ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) := key
    _ = 10 ^ 4 * (q - 1) * q ^ 3 * (5 * P) ^ 2 := by ring
    _ ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hq3)

end w660427

open w660427 in
theorem w640778 : w747612 := by
  intro hC hF hD p _ Λ ν hp hΛ hν w968821
  have hp3 : 3 ≤ p := le_trans (by norm_num) hp
  have hoff : ∀ t : ZMod p, w022217 p ≠ t • ν := by
    intro t ht
    have w846707 : t ≠ 0 := by
      rintro rfl
      have h0 := congrFun ht 0
      simp [w022217] at h0
    have hμ := w968821 ![1, 0] (by
        rw [w885393]
        intro h
        have h0 := congrFun h 0
        simp [w022217] at h0)
      (by rw [w885393, ht, w965747 t w846707])
    simp at hμ
    omega
  obtain ⟨S, x, hcard, h0, w081924, hmul, hdisj, hdiag⟩ := hF p ν hp3 hν hoff
  have hδ := hD p Λ ν hp hΛ hν w968821
  refine hC p Λ (w859511 ν) (ZMod p)ˣ S x (w396804 Λ (w241638 (w022217 p) ν)) hΛ h0 w081924 hmul
    hdisj (fun i => by rw [hdiag i]) ?_
  rw [hcard, ZMod.card_units]
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp3
  push_cast [Nat.cast_sub hp1]
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num) hp3
  have hP : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have h5 : 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) ≤ ‖w396804 Λ (w241638 (w022217 p) ν)‖ := by
    rw [← mul_div_assoc]; exact hδ
  have := w433685 (p : ℝ) _ _ hq hP h5
  rw [mul_div_assoc]
  linarith

end w387988.w875162.w457474
