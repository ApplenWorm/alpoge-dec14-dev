import P.M08271
import P.M20755
import P.M27780

namespace w439130.v850939.v567216

open w387988 w387988.v622112 w439130.v850939.v611333 Module

theorem w122872 {D D' : ℕ} (h : D ≤ D') : w733392.w491394 D (w822206 D') 1 :=
  fun _ _ _ hF t h0 h1 => w285415 (hF.trans h) t h0 h1

theorem w685227 (D : ℕ) : (1 : ℝ) ≤ w822206 D :=
  Nat.one_le_cast.2 (one_le_two.trans (w295189 D))

theorem w222305 : w873721 w263499 :=
  w022145 fun _ _ _ _ _ _ _ hm w624850 hN =>
    w628729 (w685227 _) (w122872 (Nat.mul_le_mul_left 6 hm)) w624850 hN

theorem w672366 (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (w624850 : ¬ w733392.w203433 W) (hN : w733392.w434398 W N) : N ≤ w263499 (finrank ℚ K) := by
  have h1 : (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (w733392.w176945 (w822206 (6 * finrank ℚ K)) 1
      (finrank ℚ K) : ℝ) ^ (w733392.w456038 + 2)) ^ (2 * 180 : ℝ) :=
    w733392.w905897.w664779 _ 1 (w685227 _) K (w122872 le_rfl) W N w624850 hN
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (w009571 le_rfl)
  generalize w733392.w456038 + 2 = k at h1 ⊢
  exact_mod_cast h1

end w439130.v850939.v567216

theorem w849015 : w882379 :=
  w439130.v850939.v567216.w362575
    (w439130.v850939.v567216.w270735 _ w439130.v850939.v567216.w222305)
