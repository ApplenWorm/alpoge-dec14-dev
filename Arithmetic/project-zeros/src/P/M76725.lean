module
public import P.M27415
public import P.M24607
public import P.M58205
public import P.M49757
public import P.M07097
public import P.M11857
public import P.M67832
public import P.M12300
public import P.M88122
public import P.M00188
public import P.M71103
public import P.M10674
public import P.M94734
public import P.M89781
public import P.M02033


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w407366.w450136

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w133277 {A : v746865} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : w032032 u (R / t)) : (t • u).v311397 (R : ℝ≥0) = t • u := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324, w560912.w927538 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ w846707, neg_mul, div_mul_cancel₀ _ w846707.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) w846707

theorem w975970 {A : v746865} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u x ≤ o) :
    dist (w904492.w381057 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : v296260 (A.M.Sub Unit) = 1 := w280452 A
  have w316332 : dist ((t • x).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • x)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • x).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).v311397 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [w133277 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • x).v311397 (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
    have h3 := dist_triangle ((t • x).v311397 (R : ℝ≥0)) (t • u) (t • x)
    linarith [dist_comm (t • u) (t • x)]
  have h3 := dist_triangle (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)) (t • x)
  linarith [dist_comm (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0))]

theorem w452336 {c : ℕ} (hc : 1 ≤ c) {sc : w816080} {g : w566519} (hR : w111917 c sc g) {Θ : ℝ}
    (w813904 : Real.log (g.β * sc.T) ≤ Θ) (w981415 : sc.n * Real.log sc.Y ≤ Θ) : 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ := by
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w879478
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
    linarith
  have w320978 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.w620384
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith

theorem w149128 (c : ℕ) (hc : 20 ≤ c) : 10 * c + 116 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [h]
    omega

theorem w692718 {c : ℕ} (hc : 20 ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    (10 * (c : ℝ) + 116) * Θ ≤ Θ ^ c := by
  have h1 : (10 * (c : ℝ) + 116) ≤ 2 ^ (c - 1) := by exact_mod_cast w149128 c hc
  have h2 : (2 : ℝ) ^ (c - 1) ≤ Θ ^ (c - 1) := pow_le_pow_left₀ (by norm_num) hΘ _
  have h3 : Θ ^ c = Θ ^ (c - 1) * Θ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)

theorem w366461 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

set_option maxHeartbeats 800000 in
theorem w095245 {k σ s T sq dg P n hi M Θ w229224 L2 a : ℝ} (hk : 3 ≤ k) (hσ1 : 1 ≤ σ) (hs0 : 0 ≤ s)
    (w564338 : s ≤ σ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M) (hP0 : 0 ≤ P) (hn : n ≤ Θ) (w143865 : 0 ≤ n)
    (hΘ : 2 ≤ Θ) (hcR : 0 ≤ w229224) (w262360 : 0 ≤ L2) (w831488 : L2 ≤ 1) (hsq : sq ≤ M * n)
    (w375690 : -(M * n * hi) ≤ dg) (hhi : 0 ≤ hi) (h4 : 4 * hi ≤ k * σ) (ha : 0 ≤ a)
    (w930635 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      w229224 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    a ≤ (w229224 + 5) * M * Θ := by
  have w732630 : 0 ≤ σ := by linarith
  have hK0 : 0 < k * σ := mul_pos (by linarith) (by linarith)
  have hK2 : 0 ≤ (k * σ) ^ 2 := sq_nonneg _
  have w646646 : 0 ≤ M := by linarith
  have w509288 : M * n ≤ M * Θ := mul_le_mul_of_nonneg_left hn w646646
  have w506381 : 0 ≤ M * n := mul_nonneg w646646 w143865
  have t1 : k ^ 2 * σ ^ 2 * sq ≤ (k * σ) ^ 2 * (M * Θ) := by
    have h := mul_le_mul_of_nonneg_left (hsq.trans w509288) hK2
    calc k ^ 2 * σ ^ 2 * sq = (k * σ) ^ 2 * sq := by ring
      _ ≤ _ := h
  have t2 : -(2 * k * σ * dg) ≤ (k * σ) ^ 2 * (M * Θ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left w375690 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h2 : M * n * hi ≤ M * n * (k * σ / 4) := mul_le_mul_of_nonneg_left (by linarith) w506381
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h5 := mul_le_mul_of_nonneg_left w509288 hK2
    linarith
  have w823203 : 2 * P * n * hi ^ 2 * L2 ≤ (k * σ) ^ 2 * (M * Θ) / 8 := by
    have w420040 : hi ≤ k * σ / 4 := by linarith
    have hh : hi ^ 2 ≤ (k * σ) ^ 2 / 16 := by linarith [mul_le_mul w420040 w420040 hhi (by linarith)]
    have w773064 : P * n ≤ M * Θ := mul_le_mul hP hn w143865 (by linarith)
    have w946984 : P * n * L2 ≤ M * Θ := by
      linarith [mul_le_of_le_one_right (mul_nonneg hP0 w143865) w831488]
    have w912229 : 0 ≤ P * n * L2 := mul_nonneg (mul_nonneg hP0 w143865) w262360
    have h := mul_le_mul (by linarith : 2 * (P * n * L2) ≤ 2 * (M * Θ)) hh (sq_nonneg hi) (by linarith [mul_nonneg w646646 (by linarith : (0 : ℝ) ≤ Θ)])
    linarith
  have hX : k ^ 2 * σ * s ≤ (k * σ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left w564338 (mul_nonneg (sq_nonneg k) w732630)]
  have w639332 : 0 ≤ w229224 * (M ^ 2 * Θ + 1) := mul_nonneg hcR (by linarith [mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ Θ)])
  have w748634 := mul_le_mul_of_nonneg_left hX w639332
  have w874698 : k ^ 2 * σ * (σ / T) ≤ (k * σ) ^ 2 := by
    have h1 : σ / T ≤ σ := div_le_self w732630 hT
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg k) w732630)
    linarith
  have hV : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) w646646]
  have w023476 : M ^ 2 * Θ ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (1 : ℝ) ≤ Θ)) (sq_nonneg M)]
  have hV2 : 2 * (M * Θ) ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hV (by linarith : (0 : ℝ) ≤ M * Θ)]
  have hc : M * Θ * (13 / 8) + w229224 * (M ^ 2 * Θ + 1) + 1 ≤ ((w229224 + 5) * M * Θ) ^ 2 := by
    have e : ((w229224 + 5) * M * Θ) ^ 2 = (w229224 ^ 2 + 10 * w229224 + 25) * (M * Θ) ^ 2 := by ring
    rw [e]
    have hV4 : 4 ≤ (M * Θ) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left w023476 hcR, mul_nonneg (sq_nonneg w229224) (sq_nonneg (M * Θ)),
      mul_le_mul_of_nonneg_left hV4 hcR]
  have h5 := mul_le_mul_of_nonneg_left hc hK2
  have hsum : (k * σ * a) ^ 2 ≤ (k * σ * ((w229224 + 5) * M * Θ)) ^ 2 := by
    linarith [w930635, t1, t2, w823203, w748634, w874698, h5]
  have w055743 : 0 ≤ k * σ * ((w229224 + 5) * M * Θ) := by
    have : 0 ≤ (w229224 + 5) * M * Θ := mul_nonneg (mul_nonneg (by linarith) w646646) (by linarith)
    exact mul_nonneg hK0.le this
  have w911673 := w366461 w055743 hsum
  exact le_of_mul_le_mul_left w911673 hK0

set_option maxHeartbeats 800000 in
theorem w602904 {k σ s T sq dg P n hi M Θ w229224 w166801 L2 a b F : ℝ}
    (hk : 0 ≤ k) (w619246 : σ = s * s) (hs : 1 ≤ s) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M)
    (hP0 : 0 ≤ P) (hn : n ≤ Θ) (w143865 : 0 ≤ n) (hΘ : 2 ≤ Θ) (hcR : 0 ≤ w229224) (w262360 : 0 ≤ L2) (w831488 : L2 ≤ 1)
    (hb : b = (w229224 + 5) * M * Θ) (hQ : (10 * w229224 + 116) * Θ ≤ w166801) (hF0 : 0 ≤ F)
    (hF : F ≤ k * σ * a + k * (4 + 5 * (σ / T))) (hab : a ≤ b)
    (w930635 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      w229224 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    F ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg +
      w166801 * M * (hi ^ 2 + M * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) := by
  have hs0 : 0 ≤ s := by linarith
  have hσ1 : 1 ≤ σ := by rw [w619246]; exact one_le_mul_of_one_le_of_one_le hs hs
  have w732630 : 0 ≤ σ := by linarith
  have w404670 : 0 < T := by linarith
  have w646646 : 0 ≤ M := by linarith
  have hu0 : 0 ≤ σ / T := div_nonneg w732630 w404670.le
  have w859935 : σ / T ≤ σ := div_le_self w732630 hT
  have w055743 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (mul_nonneg (by linarith) w646646) (by linarith)
  have w053627 : 0 ≤ k ^ 2 := sq_nonneg k
  have w921473 : 0 ≤ k ^ 2 * σ := mul_nonneg w053627 w732630
  have w966046 : 0 ≤ k ^ 2 * σ * s := mul_nonneg w921473 hs0
  have w597482 : 0 ≤ k ^ 2 * σ * (σ / T) := mul_nonneg w921473 hu0
  have e1 : k ^ 2 * σ ≤ k ^ 2 * σ * s := le_mul_of_one_le_right w921473 hs
  have w662162 : 1 ≤ σ * s := one_le_mul_of_one_le_of_one_le hσ1 hs
  have e2 : k ^ 2 ≤ k ^ 2 * σ * s := by linarith [mul_le_mul_of_nonneg_left w662162 w053627]
  have w694113 : k ^ 2 * (σ / T) ≤ k ^ 2 * σ * (σ / T) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right w053627 hσ1) hu0
  have w033666 : k ^ 2 * (σ / T) ^ 2 ≤ k ^ 2 * σ * (σ / T) := by
    have h : (σ / T) ^ 2 ≤ σ * (σ / T) := by linarith [mul_le_mul_of_nonneg_right w859935 hu0]
    linarith [mul_le_mul_of_nonneg_left h w053627]
  have h1 : F ^ 2 ≤ (k * σ * a + k * (4 + 5 * (σ / T))) ^ 2 := pow_le_pow_left₀ hF0 hF 2
  have h2 : (k * σ * a) * (k * (4 + 5 * (σ / T))) ≤ (k * σ * b) * (k * (4 + 5 * (σ / T))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (mul_nonneg hk w732630))
      (mul_nonneg hk (by linarith))
  have h3 := mul_le_mul_of_nonneg_left e1 w055743
  have w812362 : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) w646646]
  have hM2 : 1 ≤ M ^ 2 := by linarith [mul_le_mul hM hM zero_le_one w646646]
  have w247864 : 1 ≤ M ^ 2 * Θ := by linarith [mul_le_mul hM2 (by linarith : (1 : ℝ) ≤ Θ) zero_le_one (sq_nonneg M)]
  have w432643 : M * Θ ≤ M ^ 2 * Θ := by
    linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left w646646 hM) (by linarith : (0 : ℝ) ≤ Θ)]
  have c1 : 2 * P * n * L2 ≤ w166801 * M := by
    have w773064 : P * n ≤ M * Θ := mul_le_mul hP hn w143865 (by linarith)
    have h := mul_le_mul_of_nonneg_right hQ w646646
    linarith [mul_le_of_le_one_right (mul_nonneg hP0 w143865) w831488, mul_nonneg hcR (mul_nonneg w646646 (by linarith : (0 : ℝ) ≤ Θ))]
  have c2 : w229224 * (M ^ 2 * Θ + 1) + 8 * b + 16 ≤ w166801 * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hQ (sq_nonneg M)
    rw [hb]
    linarith [mul_le_mul_of_nonneg_left w247864 hcR, mul_le_mul_of_nonneg_left w432643 hcR]
  have w915672 : 10 * b + 66 ≤ w166801 * M := by
    have h := mul_le_mul_of_nonneg_right hQ w646646
    rw [hb]
    linarith [mul_nonneg hcR (mul_nonneg w646646 (by linarith : (0 : ℝ) ≤ Θ))]
  have f1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg hi)
  have f2 := mul_le_mul_of_nonneg_right c2 w966046
  have w207706 := mul_le_mul_of_nonneg_right w915672 w597482
  linarith [h1, h2, h3, w930635, e2, w694113, w033666, f1, f2, w207706]

end w920300.v307400.w407366.w450136
