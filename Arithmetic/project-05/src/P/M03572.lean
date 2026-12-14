module
public import P.M22359

@[expose] public section

namespace w387988

private lemma w852228 (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma w618503 (x : ℝ) :
    x ^ (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = x ^ (7 : ℕ) := by
  rw [← Real.rpow_natCast]
  norm_num

private lemma w253252 (K : ℕ → ℕ) (w319278 : w846558 (w746527 K))
    {X : ℕ} {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (w159613 : w588313 W)
    (hX : w445573 W ≤ X) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| ≤ (w525256 K X : ℤ) := by
  have h := w319278 0 W hΔ w159613
  rw [w618503] at h
  have hN : (w445573 W : ℝ) ^ 7 ≤ (X : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) 7
  have h' : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      ((w525256 K X : ℕ) : ℝ) := by
    rw [w525256, Nat.cast_mul, Nat.cast_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
  exact_mod_cast h'

theorem w242668 : w538494 := by
  intro w319278
  refine ⟨fun K hK m W hΔ w159613 => ?_, fun K hK X W hΔ w159613 hX => ?_⟩
  · refine le_trans ?_ (w319278 K hK m W hΔ w159613)
    rw [← Int.cast_abs]
    exact_mod_cast le_max_right _ _
  · have hB := w253252 K (w319278 K hK) hΔ w159613 hX
    refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.cast_le (α := ℤ)).mp <;> rw [Int.natCast_natAbs]
    · exact (w852228 W.c₄ three_ne_zero).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
    · refine (w852228 W.c₆ two_ne_zero).trans ?_
      rw [sq_abs]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hB)
    · exact (le_max_right _ _).trans hB

end w387988
