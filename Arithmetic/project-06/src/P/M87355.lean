module
public import P.M68925

@[expose] public section

open NumberField IsDedekindDomain Module Height Real

namespace w461327
open w908563

theorem mono {c c' : ℕ} (h : v419420 c) (hc : c ≤ c') : v419420 c' := fun F _ _ W _ n p hp =>
  (h F W n p hp).imp (· <| (Nat.mul_le_mul_right _ hc).trans_lt ·) (· <| (Nat.mul_le_mul_right _ hc).trans_lt ·)

theorem v159485 {a e b : ℕ} (h₁ : 9 ≤ e) (h₂ : e ≤ a) (h₃ : a + e + 36 ≤ b) :
    (2 ^ 2 ^ a + 2 ^ e + 10 ^ 80) ^ (10 ^ 10 * (2 ^ e + 4)) ≤ 2 ^ 2 ^ b := by
  have k₁ : 2 ^ 9 ≤ 2 ^ e := Nat.pow_le_pow_right two_pos h₁
  have k₂ : 2 ^ e ≤ 2 ^ a := Nat.pow_le_pow_right two_pos h₂
  have k₃ : 2 ^ e ≤ 2 ^ 2 ^ a := k₂.trans Nat.lt_two_pow_self.le
  have k₄ (n : ℕ) (hn : 4 * n ≤ 2 ^ a) : 10 ^ n ≤ 2 ^ 2 ^ a :=
    (Nat.pow_le_pow_left (by norm_num) n).trans ((pow_mul 2 4 n).ge.trans (Nat.pow_le_pow_right two_pos hn))
  have w405401 : 2 ^ 2 ^ a + 2 ^ e + 10 ^ 80 ≤ 2 ^ 2 ^ (a + 1) :=
    calc _ ≤ 2 ^ (2 ^ a + 2) := by have := k₄ 80 (by omega); rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
  calc _ ≤ (2 ^ 2 ^ (a + 1)) ^ 2 ^ (e + 35) :=
        (Nat.pow_le_pow_left w405401 _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by rw [pow_add]; omega))
    _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem w968402 {A E : ℕ} (h : ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    logHeight₁ x / finrank ℚ F ≤ (1 + 1 / (((10 : ℕ) : ℝ) + 1)) *
      ((∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      A * (log |(discr F : ℝ)| / finrank ℚ F + (1 + log (finrank ℚ F)) ^ E)) : w403962 A E := fun F _ _ x h₀ h₁ => by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  refine ((div_le_iff₀ hd).1 (h F x h₀ h₁)).trans_eq ?_
  push_cast
  field

end w461327
