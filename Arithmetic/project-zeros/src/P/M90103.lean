module

public import P.M54296

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v307400.w926797

open w883580 w357961 w903466

theorem w928424 {w : w883580.w178017} (x y : w.A.M.F) : w225675 x ≤ dist x y + w225675 y := by
  have h1 := v758105 x y
  have h2 := (abs_le.mp (w248048 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := w603083 x
  have h5 := w603083 y
  nlinarith [sq_nonneg (w225675 x - w225675 y - dist x y), sq_nonneg (w225675 x - w225675 y + dist x y)]

theorem w986281 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem w399750 {T G σ' R k : ℝ} (w857782 : 1 ≤ T) (w743664 : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (w221876 : 0 ≤ R)
    (hR : R ≤ G ^ 7) : (k + 1) * R ≤ 2 * (σ' * G * T) ^ 8 := by
  have w417284 : 1 ≤ G := w857782.trans w743664
  have h2 : k + 1 ≤ 2 * T := by linarith
  have e1 : G ^ 7 ≤ G ^ 8 := pow_le_pow_right₀ w417284 (by norm_num)
  have e2 : T ≤ T ^ 8 := le_self_pow₀ w857782 (by norm_num)
  have w694113 : (1 : ℝ) ≤ σ' ^ 8 := one_le_pow₀ hσ
  have w033666 : G ^ 7 * T ≤ σ' ^ 8 * G ^ 8 * T ^ 8 := by
    have a := mul_le_mul e1 e2 (by linarith) (pow_nonneg (by linarith) _)
    have b := mul_le_mul_of_nonneg_right w694113
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ G) 8) (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 8))
    have w574061 : σ' ^ 8 * G ^ 8 * T ^ 8 = σ' ^ 8 * (G ^ 8 * T ^ 8) := by ring
    linarith
  calc (k + 1) * R ≤ (2 * T) * G ^ 7 := mul_le_mul h2 hR w221876 (by linarith)
    _ = 2 * (G ^ 7 * T) := by ring
    _ ≤ 2 * (σ' ^ 8 * G ^ 8 * T ^ 8) := by linarith
    _ = 2 * (σ' * G * T) ^ 8 := by ring

theorem w555205 {T G σ' hi k w696289 : ℝ} (w857782 : 1 ≤ T) (w743664 : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (w532320 : 0 ≤ k)
    (w800729 : σ' + hi ≤ k * σ') (w555552 : 0 ≤ σ' + hi) (h : w696289 ≤ (k + 1) * ((σ' + hi) * G ^ 20)) :
    w696289 ≤ 4 * (σ' * G * T) ^ 23 := by
  have w417284 : 1 ≤ G := w857782.trans w743664
  have w732630 : 0 ≤ σ' := by linarith
  have h2 : k + 1 ≤ 2 * T := by linarith
  have h3 : σ' + hi ≤ σ' * T := w800729.trans (by nlinarith)
  have e1 : σ' ≤ σ' ^ 23 := le_self_pow₀ hσ (by norm_num)
  have w694113 : G ^ 20 * T ^ 2 ≤ G ^ 23 * T ^ 23 :=
    mul_le_mul (pow_le_pow_right₀ w417284 (by norm_num)) (pow_le_pow_right₀ w857782 (by norm_num))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h4 : σ' * G ^ 20 * T ^ 2 ≤ (σ' * G * T) ^ 23 := by
    calc σ' * G ^ 20 * T ^ 2 = σ' * (G ^ 20 * T ^ 2) := by ring
      _ ≤ σ' ^ 23 * (G ^ 23 * T ^ 23) :=
          mul_le_mul e1 w694113 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (pow_nonneg w732630 _)
      _ = (σ' * G * T) ^ 23 := by ring
  have h5 : 0 ≤ (σ' * G * T) ^ 23 := pow_nonneg (mul_nonneg (mul_nonneg w732630 (by linarith)) (by linarith)) _
  calc w696289 ≤ (k + 1) * ((σ' + hi) * G ^ 20) := h
    _ ≤ (2 * T) * ((σ' * T) * G ^ 20) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _))
          (mul_nonneg w555552 (pow_nonneg (by linarith) _)) (by linarith)
    _ = 2 * (σ' * G ^ 20 * T ^ 2) := by ring
    _ ≤ 4 * (σ' * G * T) ^ 23 := by linarith

theorem w650610 {k c cs cp : ℕ} {m Θ hi w716763 w370372 : ℝ} (w809222 : 3 ≤ k) (hc : 1000 ≤ c) (hPl : 2 * cp ≤ cs)
    (hhi : 0 ≤ hi) (w005949 : 0 ≤ w370372) (w394628 : m ≤ Θ) (hm0 : 0 ≤ m) (w650868 : 0 < cs → 1 ≤ Θ)
    (w381300 : w370372 ^ 2 ≤ 4 * (cs : ℝ) * (m + Θ + 1)) :
    14 * ((k : ℝ) + 1) * w370372 + 2 * (cp : ℝ) ≤ c * Θ ^ 2 * ((cs : ℝ) * (hi * √(10 * Real.log w716763 / w716763) + k)) / 2 := by
  have w471488 : (3 : ℝ) ≤ k := by exact_mod_cast w809222
  have w005295 : (2 : ℝ) * cp ≤ cs := by exact_mod_cast hPl
  have w494859 : 0 ≤ hi * √(10 * Real.log w716763 / w716763) := mul_nonneg hhi (Real.sqrt_nonneg _)
  have w524411 : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos cs with h0 | hpos
  · have hV : w370372 ^ 2 ≤ 0 := by
      have := w381300
      rw [h0, Nat.cast_zero, mul_zero, zero_mul] at this
      exact this
    have w674670 : w370372 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hV (sq_nonneg _))
    have hcp : cp = 0 := by omega
    rw [w674670, hcp, h0]; simp
  · have hΘ : 1 ≤ Θ := w650868 hpos
    have w039680 : (1 : ℝ) ≤ cs := by exact_mod_cast hpos
    set V : ℝ := 4 * (cs : ℝ) * (m + Θ + 1) with w885043
    have hV1 : 1 ≤ V := by
      have := one_le_mul_of_one_le_of_one_le w039680 (by linarith : (1 : ℝ) ≤ m + Θ + 1)
      rw [w885043]; linarith
    have w528567 : V ≤ V ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV1 (by linarith : (0 : ℝ) ≤ V)
      rw [sq]; linarith
    have w551429 : w370372 ≤ V := w986281 w005949 (by linarith) (w381300.trans w528567)
    have w155282 : Θ ≤ Θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΘ (by linarith : (0 : ℝ) ≤ Θ)
      rw [sq]; linarith
    have w245356 : V ≤ 12 * (cs : ℝ) * Θ ^ 2 := by
      have a := mul_le_mul_of_nonneg_left (by linarith : m + Θ + 1 ≤ 3 * Θ) (by positivity : (0 : ℝ) ≤ 4 * cs)
      have b := mul_le_mul_of_nonneg_left w155282 (by positivity : (0 : ℝ) ≤ 12 * cs)
      rw [w885043]; linarith
    have w747348 : 14 * ((k : ℝ) + 1) * w370372 ≤ 14 * (2 * k) * (12 * (cs : ℝ) * Θ ^ 2) :=
      mul_le_mul (by linarith) (w551429.trans w245356) w005949 (by positivity)
    have w583709 : (2 : ℝ) * cp ≤ 2 * k * cs * Θ ^ 2 := by
      have h1 : (1 : ℝ) ≤ k * Θ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΘ)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs)
      linarith
    have w462446 : (0 : ℝ) ≤ k * cs * Θ ^ 2 := by positivity
    have w810668 : (0 : ℝ) ≤ c * Θ ^ 2 * cs * (hi * √(10 * Real.log w716763 / w716763)) := mul_nonneg (by positivity) w494859
    have w623347 := mul_le_mul_of_nonneg_right (by linarith : (676 : ℝ) ≤ c) w462446
    linarith

end w920300.v307400.w926797
