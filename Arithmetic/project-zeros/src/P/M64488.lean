module

public import P.M29811

@[expose] public section

namespace w920300.w502244.w767491.w056442

theorem w903224 {k : ℕ} (hk : 1 ≤ k) {c w119097 : ℕ} {C R₀ t s Θ M a H T : ℝ} (ht : 0 < t) (w082701 : t = s ^ 2)
    (hs1 : 1 ≤ s) (w099518 : (k : ℝ) ≤ s) (w285456 : 100 ≤ Θ) (hM1 : 1 ≤ M) (w579527 : C ≤ Θ ^ w119097)
    (w130666 : 10 ^ 8 * Θ ^ (w119097 + 3) ≤ Θ ^ c) (w430930 : 10 ^ 8 * Θ ^ (w119097 + 5) ≤ Θ ^ c) (w602379 : (k : ℝ) ≤ T)
    (w154330 : Real.log T ≤ Θ) (hρ : R₀ ≤ 207 * Θ ^ 2 * Real.sqrt M * t) (hR1 : 1 ≤ R₀) (w350689 : 1 ≤ a)
    (w158765 : a ≤ 2) (w119855 : 1 ≤ H) (w226872 : Real.log (2 * H) ≤ 2 * Θ)
    (w615223 : k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t) :
    C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤ k * t * (M * Θ ^ c * t) / 4 ∧
      C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤ k * t * (M * Θ ^ c * t) / 4 := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w646646 : (0 : ℝ) ≤ M := by linarith
  have w631381 := Real.sqrt_nonneg M
  have w432643 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt w646646
  have w139706 : Real.sqrt M ≤ M := w696959 hM1
  have w516474 : 0 ≤ Θ ^ w119097 := pow_nonneg w423507.le _
  have w023080 : 0 ≤ (k : ℝ) * M * t ^ 2 := by positivity
  have w401770 : 0 ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by positivity
  have w316332 : (k : ℝ) * t * (M * Θ ^ c * t) / 4 = Θ ^ c * (k * M * t ^ 2) / 4 := by ring
  constructor
  · have w063005 : 0 ≤ Real.log (Real.exp 1 * k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hlk : Real.log (Real.exp 1 * k) ≤ 2 * Θ := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt (by linarith)), Real.log_exp]
      have := Real.log_le_log (by linarith) w602379
      linarith
    have hy0 : 0 ≤ (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) w063005
    have hy : (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤
        k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ) := by
      have w674330 : (2 * R₀) ^ 2 ≤ (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have w399631 := mul_le_mul w674330 hlk w063005 (sq_nonneg _)
      have w514551 := mul_le_mul_of_nonneg_left w399631 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hC := mul_le_mul w579527 hy hy0 w516474
    have w679729 : Θ ^ w119097 * ((k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ)) =
        342792 * Θ ^ (w119097 + 5) * (k * M * t ^ 2) := by
      calc _ = 342792 * (Θ ^ w119097 * Θ ^ 5) * (k * (Real.sqrt M * Real.sqrt M) * t ^ 2) := by ring
        _ = _ := by rw [w432643, ← pow_add]
    have w957859 := mul_le_mul_of_nonneg_right w430930 w023080
    have w748074 := mul_nonneg (pow_nonneg w423507.le (w119097 + 5)) w023080
    have w164545 : C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) =
        C * ((k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k)) := by ring
    rw [w164545, w316332]
    linarith only [hC, w679729, w957859, w748074]
  · have w491674 : (1 : ℝ) ≤ 2 * a * H := by nlinarith
    have w174047 : (1 : ℝ) ≤ k * (2 * R₀) := by nlinarith
    have w463900 : Real.log (2 * a * H * k * (2 * R₀)) = Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      rw [show (2 : ℝ) * a * H * k * (2 * R₀) = (2 * a * H) * (k * (2 * R₀)) by ring,
        Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have w203211 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have w239942 : Real.log (2 * a * H) ≤ 3 * Θ := by
      have e1 : Real.log (2 * a * H) ≤ Real.log (2 * (2 * H)) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_mul (x := 2) (y := 2 * H)  (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have w942730 : (k : ℝ) * (2 * R₀) ≤ t ^ 2 := by
      have w674330 : (k : ℝ) * (2 * R₀) ≤ k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have w514551 := mul_le_mul_of_nonneg_right w615223 ht.le
      have e : (k : ℝ) * (2 * (207 * Θ ^ 2 *  Real.sqrt M * t)) = k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) * t := by
        ring
      have e2 : t * t = t ^ 2 := by ring
      linarith
    have hlt : Real.log (k * (2 * R₀)) ≤ 4 *  s := by
      have e1 : Real.log (k * (2 * R₀)) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) w942730
      have e2 : Real.log (t ^ 2) = 4 * Real.log s := by
        rw [w082701, ← pow_mul, Real.log_pow]
        norm_num
      have w694113 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have w308160 : 0 ≤ Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      have := Real.log_nonneg w491674
      have := Real.log_nonneg w174047
      linarith
    have hc1 : 0 ≤ (k : ℝ) ^ 2 * (2 * (207 *  Θ ^ 2 * Real.sqrt M * t)) := by positivity
    have hy0 : 0 ≤ (k : ℝ) ^ 2 * (2 * R₀) *   Real.log (2 * a * H * k * (2 * R₀)) := by
      rw [w463900]
      exact mul_nonneg (by positivity) w308160
    have hy : (k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤
        k ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s) := by
      rw [w463900]
      have w674330 : Real.log (2 * a * H) + Real.log (k * (2 * R₀)) ≤ 3 * Θ + 4 * s := by linarith
      have w399631 := mul_le_mul (mul_le_mul_of_nonneg_left
        (show 2 * R₀ ≤ 2 * (207 * Θ ^ 2 * Real.sqrt M * t) by linarith) (sq_nonneg (k : ℝ))) w674330 w308160 hc1
      linarith
    have hC := mul_le_mul w579527 hy hy0 w516474
    have w514551 : 3 * Θ + 4 * s ≤ 7 * Θ * s := by nlinarith
    have w532452 := mul_le_mul w099518 w139706 w631381 (by linarith)
    have c1 : 0 ≤ Θ ^ w119097 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) := mul_nonneg w516474 hc1
    have w630743 := mul_le_mul_of_nonneg_left w514551 c1
    have e1 : Θ ^ w119097 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (7 * Θ * s) =
        2898 * Θ ^ (w119097 + 3) * (k * t * s) * (k * Real.sqrt M) := by ring
    have c2 : 0 ≤ 2898 * Θ ^ (w119097 + 3) * ((k : ℝ) * t * s) := by
      have := pow_nonneg w423507.le (w119097 + 3)
      have : 0 ≤ (k : ℝ) * t * s := by positivity
      positivity
    have w367541 := mul_le_mul_of_nonneg_left w532452 c2
    have e2 : 2898 * Θ ^ (w119097 + 3) * ((k : ℝ) * t * s) * (s * M) = 2898 * Θ ^ (w119097 + 3) * (k * M * t ^ 2) := by
      rw [show t ^ 2 = t * s ^ 2 by rw [← w082701]; ring]
      ring
    have w924906 := mul_le_mul_of_nonneg_right w130666 w023080
    have hn3 := mul_nonneg (pow_nonneg w423507.le (w119097 + 3)) w023080
    have w164545 : C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) =
        C * ((k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀))) := by ring
    have w717726 : Θ ^ w119097 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s)) =
        Θ ^ w119097 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (3 * Θ + 4 * s) := by ring
    rw [w164545, w316332]
    linarith only [hC, w717726, w630743, e1, w367541, e2, w924906, hn3]

end w920300.w502244.w767491.w056442
