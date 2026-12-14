import P.M98672
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.H
open Matrix Complex Filter Topology
open W (w225675 w093127 w039537 w921278 w739545 w409063)
open w964983 (v376252 w595371 v930430 w731612 w379299 w488775 w854751)
open N (v298013 w165337)
open N.w019269 (w508730 w863079 w356276 w402188)
open w964983.Y (w007744 v554185 w754151 w911380 w354353 w038680 w241474 w043041 w697322 w341187 w766587 w868153)
open w964983.P (w733844 w611667 w350410)
open U
open scoped N.w931005
open w964983.P (v879687 v201174 E w171605 w697890 w836294 w623947)
variable {D : w063846} {y : w295602 D.n ℝ}
variable (hy : y ∈ D.X)
include hy
variable {a : D.w498032} {c : w295602 a.m ℝ}
omit hy
theorem w294769 : w104656 := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [w564210] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have w095620 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := w026144 hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (w816584 hy (w761881 j) _ (by simpa using k)).elim fun _ t => w061174 hy t) fun k => by
        rw [← norm_ne_zero_iff, w272321 hy, G, w345340, w115279, show (I * (2 * ζ.im : ℝ)) • v337716 (w283547 (a.N j)) =
          (2 * I) • v337716 (ζ.im • w283547 (a.N j)) from funext fun i => by simp only [v337716, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (w820551 hy).ne' (norm_ne_zero_iff.2 (w224433 hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((w130284 hy).w374192 (w283547 (a.N j))))
        rw [N.A.w857025]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => v554185 (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => w007744 y (G a (Pi.single j 1) z), fun t => ‖w495851 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / v376252 D y,
    (w206136 hy j).atTop_div_const (w820551 hy), ?_, fun f hf z m => (w246585 hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(w648397 a j z).subst (motive := fun g => w165337 D g y _) (T' z m), by
      rw [← w648397, w915672 hy (T' z m), div_mul_cancel₀ _ (w820551 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have w930011 : δ ≤ 1 := by nlinarith
  have k := w810220 hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have w456038 := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have w475049 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at w456038
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [w971189] at k
  refine (le_div_iff₀ (w820551 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (w820551 hy).le) k)
  push_cast
  nlinarith⟩
end w581521.w926680.H
