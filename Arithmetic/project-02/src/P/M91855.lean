import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)

theorem w826987 : w207752 := by
  intro w566272 w850199 w514295 w223887 _ w676694 w400779 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have w169087 := a.w464261 N s t y hN hst hrp
  have hmid : K.w698470 y := (w223887 K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have w305054 := (w566272 K.S a.F).rep _ _ y _ _ _ hrp.2
  have w816537 : K.S.w836350 a.F y (N * K.w485201 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at w305054
    exact w305054
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w513829 := hK.w705503
  have w605702 := hK.w582702
  have w931234 := hK.w317451 10
  have w988032 := hK.w317451 40
  have w852873 := hK.w317451 50
  have he0 : 0 ≤ (N : ℝ) * K.w485201 50 := mul_nonneg (Nat.cast_nonneg N) w852873.le
  have htop := a.top y (N * K.w485201 50) hmid he0 w816537
  unfold v166225.w781854 at htop
  have w887369 := ((w676694 K hK).2 a.F a.w975828 a.w024166 (w850199 K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.w695891 (show 10 <        59 by norm_num)
  have w254702 := (w400779 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) w887369 hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : w225675 y.w219048 ≤ N * (9 / 10 * K.Q * K.lam) + N * K.w485201 50 := by
    have hw := ((w514295 K dep τ hK hS).w443029 N s t hst).1
    have := (abs_le.1 w254702).2
    linarith
  have hQe : (K.Q : ℝ) * K.w485201 10 = K.w485201 9 := hK.w825735 9
  have w728164 : (K.Q : ℝ) ^ 11 * K.w485201 50 = K.w485201 39 := hK.w576254 (by norm_num)
  have w502008 : K.w485201 50 ≤ K.lam := by
    have := hK.w841343 (show 0 ≤ 50 by norm_num)
    rwa [v479324.w306008.w962076] at this
  have w564439 := hK.w059576 (show 9 < 10 by norm_num)
  have w773800 := hK.w059576 (show 9 < 39 by norm_num)
  have w785064 := hK.w059576 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) w513829.le) (zero_le_one.trans w605702)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 w605702
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 w513829.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.w485201 10 * K.J * w225675 y.w219048 ≤
      K.w485201 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.w485201 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg w931234.le w513829.le)
  have a2 : K.w485201 10 * K.J * (N * K.w485201 50) ≤ K.w485201 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.w485201 10 * K.J * (N * K.w485201 50) = (K.w485201 10 * K.J * N) * K.w485201 50 := by ring
      _ ≤ (K.w485201 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left w502008 (mul_nonneg (mul_nonneg w931234.le w513829.le) (Nat.cast_nonneg N))
      _ = K.w485201 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.w485201 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.w485201 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have w560602 : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.w485201 50) =
      K.w485201 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← w728164]; ring
  have w531508 : K.w485201 40 * K.J ≤ K.w485201 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 w988032.le
  have w976532 := mul_le_mul_of_nonneg_right w564439 hP0
  have w632095 := mul_le_mul_of_nonneg_right w773800 hP0
  have w694964 := mul_le_mul_of_nonneg_right w785064 hP0
  have w069654 := mul_nonneg (hK.w317451 9).le hP0
  linarith

end w439130.w906888.w682013.v992012
