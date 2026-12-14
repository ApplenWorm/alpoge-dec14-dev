import P.M77876
import P.M24522
import P.M58663
import P.M61322

noncomputable section
namespace w439130.w873140
open w357961 w357961.w075803 E E.w969710

theorem w292493 (scale : w675897) (hL : w086438) {T : w673368} {w441847 : T.V → ℝ}
    {s : w560388.w816080} {m Q₀ : ℕ} {J : ℝ} (hyp : w541061.v724991 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k)
    (w513829 : w257939 T.n m ≤ J) (w686030 : (100 * m ^ 3) ^ 12 ≤ Q₀) : w285098 T w441847 s m Q₀ J := by
  obtain ⟨w097175⟩ := G.w148654
  obtain ⟨A⟩ := w811547 w097175
  obtain ⟨d⟩ := w378748 A
  obtain ⟨-, n0, hQ, w824767⟩ := w403962.w816080.w787507 hyp
  have w778835 : 10 ^ 6 * (w403962.w847092 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ w824767
    have h₁ : w403962.w847092 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold w403962.w847092; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (w403962.w847092 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, w717004, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [w257939, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) w513829)
  have hT : 10 ^ 6 * ((w403962.w847092 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ w717004
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 w778835)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := w403962.w816080.w595403 (w479996 hT hK (w859533 n0 hT hK depth)) hQ w824767 w717004
  obtain ⟨S, num, w641148, sizes⟩ := hL d (w403962.w233010.w619976.w196616 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact w062420 ⟨num, w641148, hQ, n0, w824767, w717004, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans w513829) w686030

theorem w177196 : w450963 := fun scale hL T _ _ m _ hyp hl w513829 =>
  have hQ := (w403962.w816080.w787507 hyp).2.2.1
  w292493 scale @hL hyp hl w513829
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold v533259; omega) _))

end w439130.w873140
