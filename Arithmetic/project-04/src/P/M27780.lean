import P.M95958
import P.M02776
import P.M28823

namespace w439130.v850939.v611333

open w387988 w733392 w733392.w556726 w733392.F Module

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ}

theorem w332051 (hW : w182528 W) (hst : w434398 W N) {l : AlgebraicClosure K} (w068746 : w825720 W l) :
    N ≤ w139480 (finrank ℚ K) (v818239 l) N ^ 90 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨ι, Λ, w545927, K1, _, _, w842246, l1, r, w239942, hg, w110546⟩ := w933924 K W N l w068746 hst hN
  have w950397 : v818239 l1 = v818239 l := by rw [← w170631 K1 ℂ w842246 l1, w239942, w170631 _ ℂ ι l]
  have hnn : 0 ≤ v818239 l := w891485.w704905 l
  have hdR : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.2 finrank_pos
  have w795411 : (finrank ℚ K1 : ℝ) ≤ 36 * (finrank ℚ K : ℝ) := by exact_mod_cast w110546
  have w587115 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have w744108 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have w911673 := w891485.w211922
  have hH : 26 ≤ 3 * v818239 l + 26 * Real.log (6 * (N : ℝ)) := by linarith
  have hceil : 36000 * (finrank ℚ K : ℝ) * (3 * v818239 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (w139480 (finrank ℚ K) (v818239 l) N : ℝ) := Nat.le_ceil _
  have w767044 : v750528 l1 Λ.N = 3 * v818239 l + 26 * Real.log (6 * (N : ℝ)) := by rw [v750528, w950397, w545927]
  have w006114 : (46000 : ℝ) ≤ (w139480 (finrank ℚ K) (v818239 l) N : ℝ) := by nlinarith
  have w774704 := w594063 (ι l) Λ K1 w842246 l1 r w239942 hg
  obtain ⟨_, w573381⟩ := w068746
  refine w545927.ge.trans (w387586 (ι l) Λ _ K1 w842246 l1 r w239942 hg ?_ ?_ (by exact_mod_cast w006114)
    (w918653 hW w573381 ι Λ.L1 Λ.w924319)).2
  · rw [w545927, w950397] at w774704
    linarith
  · rw [w767044]
    nlinarith

theorem w319173 (hW : w182528 W) (hst : w434398 W N) :
    (N : ℝ) ≤ 10 ^ 1800 * ((finrank ℚ K : ℝ) * (1 + v818239 W.j)) ^ (180 : ℝ) := by
  obtain ⟨l, w068746⟩ := w457279.w370003 W
  exact w457279.w759478 _ _ _ _ finrank_pos (w891485.w704905 _) (w769844 K W l w068746)
    (w332051 hW hst w068746)

theorem w569957 {n c κ k X d h : ℝ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k)
    (hX : 1 ≤ X) (w579870 : 0 ≤ d) (hd : d ≤ k) (hh : 0 ≤ h) (w574403 : n ≤ X ∨ h ≤ X * Real.log (6 * n))
    (hE : n ≤ c * (d * (1 + h)) ^ κ) : n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  rcases w574403 with h1 | h2
  · have w512847 : X ≤ 2 * κ * (X * k ^ 2) :=
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have hZ2 := Real.self_le_rpow_of_one_le (hX.trans w512847) (by linarith : (1 : ℝ) ≤ 2 * κ)
    exact ((h1.trans w512847).trans hZ2).trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
  · exact w435240.w360929 n c κ k X d h hn hc hκ hk hX w579870 hd hh h2 hE

theorem w628729 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : w491394 (6 * finrank ℚ K) A B)
    (hW : w182528 W) (hst : w434398 W N) :
    (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (w176945 A B (finrank ℚ K) : ℝ) ^ (w456038 + 2)) ^ (2 * 180 : ℝ) := by
  have hk : (1024 : ℝ) ≤ (w176945 A B (finrank ℚ K) : ℝ) := by exact_mod_cast w936218 hA B finrank_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) _)
  rw [pow_add]
  exact w569957 (Nat.one_le_cast.2 hN) (one_le_pow₀ (by norm_num)) (by norm_num) (by linarith)
    (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _) (w435240.w818374 hA B _) (w891485.w704905 _)
    ((w905897.w250454 A B hA K hU W N hst).imp_left fun h => (Nat.cast_le.2 h).trans_eq (Nat.cast_pow _ _))
    (w319173 hW hst)

end w439130.v850939.v611333
