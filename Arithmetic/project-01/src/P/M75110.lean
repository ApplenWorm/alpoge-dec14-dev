import P.M72626

namespace w439130.w078010
open w439130.V.v817492 w439130.w906888 w439130.v274497 NumberField Module
open w351061 (ht)

private theorem w083531 (F : Type) [Field F] [NumberField F] : 0 ≤ w697787 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold w697787
  positivity

private theorem w488754 {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ v319926 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold v319926
  linarith

private theorem w588832 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ w522146 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = w522146 0 b := by simp only [w522146]; ring

private theorem w531116 (hF : w575420) (b : ℕ) : w522146 0 b ≤ v538031 0 2 b := by
  have h := ((hF 0).2.2 (w522146 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem w886671 (hF : w575420) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ v538031 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ w522146 0 g := w588832 g
    _ ≤ v538031 0 2 g := w531116 hF g

theorem w378684 : w511836 := by
  intro hF F _ _ K W g γ _ c J hK hW w513829
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (v538031 0 2 g : ℝ) := by
    exact_mod_cast w886671 hF hK hW
  have he := w083531 F
  have hh := w488754 c
  have hL : (0 : ℝ) ≤ (v538031 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * w697787 F
      ≤ (v538031 0 2 g : ℝ) * w697787 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := w513829

end w439130.w078010
