module
public import P.M35628

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w448077 : w565142 := by
  intro L _ _ ρ j₁ j₂ p N A g hp hN hA hρ hg w169087 w075085
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hA' : (A / p : ℝ) ≤ 10 ^ 8 * N := by
    rw [div_le_iff₀ hp0]
    have h : (A : ℝ) ≤ 10 ^ 8 * p * N := by exact_mod_cast hA
    linarith
  have key := w023369 (B := 10 ^ 8) (C := 10 ^ 30) hp.one_le hN
    (by norm_num) hA' hρ hg w169087 w075085
  have w774704 : ∀ x : L, 0 ≤ ht x := fun x =>
    div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have w463900 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hX : 0 ≤ ht j₁ + ht j₂ + log p ^ 3 := by
    have := w774704 j₁
    have := w774704 j₂
    positivity
  generalize ht j₁ + ht j₂ + log p ^ 3 = X at key hX ⊢
  generalize hC : (10 : ℝ) ^ 30 = C at key ⊢
  have w819175 : 0 ≤ C := hC ▸ by positivity
  nlinarith [mul_nonneg w819175 hX]

end w387988
