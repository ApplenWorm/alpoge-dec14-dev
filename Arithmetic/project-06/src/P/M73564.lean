import P.M19687
import P.M73812

noncomputable section
namespace w439130.E.w816080
open w357961

theorem w841890 (model : w016441) (w763812 : w682959) (st : w836271) {T : w673368} {s : w560388.w816080} {m Q' : ℕ}
    {J t : ℝ} (hyp : w541061.v724991 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (w717004 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((w487940 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ w468998 2000 T.n ≤ J) (w463900 : Real.log J ≤ t) :
    w541061.w436298 T s m Q' J := by
  obtain ⟨w097175⟩ := model
  obtain ⟨A⟩ := w811547 w097175
  obtain ⟨d⟩ := w378748 A
  obtain ⟨-, n0, hQ, w824767⟩ := w787507 hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.w247256 w763812 T.n _ _ _ _ J t (w790156.w154650 c hT hK w463900).1 hQ w824767 w717004
  obtain ⟨S, num, w641148, sizes, -⟩ := w790156.w772661 d (w785088.w196616 d) c hT hK w463900 _ s₁ s₂
  exact w319698 w763812 st ⟨num, w641148, hQ, n0, w824767, w717004, sizes⟩ hyp tol

def w967671 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * w468998 2000 n ^ 2)

theorem w237565 {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have w575353 : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos w575353).trans (by linarith)
  have w079641 : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, w079641]
  nlinarith [mul_le_mul_of_nonneg_left l1 w450000, mul_le_mul_of_nonneg_right r1 w575353.le]

theorem w252913 (model : w016441) (w763812 : w682959) (st : w836271) {T : w673368} {s : w560388.w816080}
    {m Q' : ℕ} {J : ℝ} (hyp : w541061.v724991 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (w513829 : (w967671 T.n m : ℝ) ≤ J) :
    w541061.w436298 T s m Q' J := by
  obtain ⟨-, -, hQ, w824767⟩ := w787507 hyp
  have w456038 : 1 ≤ w468998 2000 T.n := by unfold w468998; omega
  have mQ : w487940 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold w487940; omega
  unfold w967671 at w513829
  rw [Nat.cast_pow] at w513829
  have w426656 : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have w978513 : (w487940 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have w413276 : (1 : ℝ) ≤ Q := by linarith
  have w847787 : 0 < J := (pow_pos (by linarith) _).trans_le w513829
  have w122031 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (w468998 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast w456038)
  have w479897 : 200 * (w468998 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) w513829
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine w841890 model w763812 st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((w487940 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w426656 3)
          have h₂ : (w487940 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ w413276 (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ w413276 (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans w513829
    · rw [max_eq_right h]
      exact (w237565 (by linarith) (by linarith)).trans_eq (Real.exp_log w847787)

end w439130.E.w816080
