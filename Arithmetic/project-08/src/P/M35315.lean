import P.M77876
import P.M24522

noncomputable section
namespace w439130.w873140
open w357961 w357961.w075803 E E.w816080 E.w969710

theorem w177196 : w450963 := by
  intro scale hL T w441847 s m J hyp hl w513829
  obtain ⟨w097175⟩ := G.w148654
  obtain ⟨A⟩ := w811547 w097175
  obtain ⟨d⟩ := w378748 A
  obtain ⟨-, n0, hQ, w824767⟩ := w787507 hyp
  have w456038 : v533259 T.n * 530 ≠ 0 := by unfold v533259; omega
  have w778835 : 10 ^ 6 * (w487940 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ w824767
    have h₁ : w487940 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold w487940; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (w487940 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, w717004, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [w257939, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) w513829)
  have hT : 10 ^ 6 * ((w487940 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ w717004
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 w778835)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := w652370.w247256 w763812 T.n _ _ _ _ J t (w479996 hT hK (w859533 n0 hT hK depth)) hQ w824767 w717004
  obtain ⟨S, num, w641148, sizes⟩ := hL d (w785088.w196616 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact w062420 ⟨num, w641148, hQ, n0, w824767, w717004, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans w513829)
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow w456038 _))

end w439130.w873140
