module

public import P.M49566

@[expose] public section

namespace w920300.v468098.w167928.w306123

theorem w852859 {h T : ℝ} (hh : 1 ≤ h) (hT : 100 ≤ T) : 1 ≤ Real.log (h * T) := by
  rw [Real.le_log_iff_exp_le (mul_pos (by linarith) (by linarith))]
  have := Real.exp_one_lt_d9
  nlinarith

theorem w896061 {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10000) : Real.sqrt η ≤ 1 / 100 ∧ η ≤ Real.sqrt η := by
  have hs : Real.sqrt η ≤ 1 / 100 := by
    calc Real.sqrt η ≤ Real.sqrt ((1 / 100) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 100 := Real.sqrt_sq (by norm_num)
  refine ⟨hs, ?_⟩
  have := Real.mul_self_sqrt h0.le
  have := Real.sqrt_nonneg η
  nlinarith

theorem w617686 {ε s n q C : ℝ} (hε0 : 0 ≤ ε) (hs : 0 ≤ s) (hn : 1 ≤ n) (hq : 20 * n ≤ q) (hC : C ≤ n)
    (h : (ε + s) * n * q ^ 2 ≤ n ^ 2) : C * ε ≤ 1 / 400 := by
  have w143865 : 0 ≤ n := by linarith
  have w087246 : ε * n * q ^ 2 ≤ n ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) w143865) (sq_nonneg _)) h
  have w105579 : ε * n * (20 * n) ^ 2 ≤ ε * n * q ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hq 2) (mul_nonneg hε0 w143865)
  have w358612 : ε * (400 * n) * n ^ 2 ≤ 1 * n ^ 2 := by nlinarith
  have w862949 : ε * (400 * n) ≤ 1 := le_of_mul_le_mul_right w358612 (pow_pos (by linarith) 2)
  nlinarith [mul_le_mul_of_nonneg_right hC hε0]

theorem v164742 {lo C n a q q₁ L : ℝ} (w262360 : 0 < L) (w831488 : L ≤ 1) (w177481 : 0 ≤ C * n) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hdiff : q - q₁ ≤ C * n) (hlo : lo + (C + 20) * n + 4 * a ≤ q * L) : lo ≤ (q₁ - 3 * a - 8 * n) * L := by
  have h1 : (q - C * n) * L ≤ q₁ * L := mul_le_mul_of_nonneg_right (by linarith) w262360.le
  have h2 : (3 * a + 8 * n) * L ≤ 3 * a + 8 * n := mul_le_of_le_one_right (by linarith) w831488
  have h3 : C * n * L ≤ C * n := mul_le_of_le_one_right w177481 w831488
  nlinarith

theorem w836243 {S D C h W ρ X Θ : ℝ} (hΘ : 100 ≤ Θ) (hS0 : 0 ≤ S) (hS : S ≤ 2 * Θ) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) (w819175 : 0 ≤ C) (w641282 : C ≤ Θ) (hh : 0 ≤ h) (w547309 : 0 ≤ W) (hW : W ≤ Θ) (w401770 : 0 ≤ ρ)
    (hρ : ρ ≤ 2 * Θ) (w966046 : 0 ≤ X) (hX : X ≤ 2 * Θ) :
    0 ≤ S * D + C * h * W * ρ * X ∧ S * D + C * h * W * ρ * X + h ≤ h * Θ ^ 6 := by
  have w423507 : 0 ≤ Θ := by linarith
  have t1 : S * D ≤ 2 * Θ * (h * Θ) := mul_le_mul hS hD hD0 (by linarith)
  have p1 : 0 ≤ C * h := mul_nonneg w819175 hh
  have p2 : 0 ≤ C * h * W := mul_nonneg p1 w547309
  have w042049 : 0 ≤ C * h * W * ρ := mul_nonneg p2 w401770
  have t2 : C * h * W * ρ * X ≤ Θ * h * Θ * (2 * Θ) * (2 * Θ) := by
    have a1 := mul_le_mul_of_nonneg_right w641282 hh
    have a2 := mul_le_mul a1 hW w547309 (mul_nonneg w423507 hh)
    have a3 := mul_le_mul a2 hρ w401770 (mul_nonneg (mul_nonneg w423507 hh) w423507)
    exact mul_le_mul a3 hX w966046 (mul_nonneg (mul_nonneg (mul_nonneg w423507 hh) w423507) (by linarith))
  refine ⟨add_nonneg (mul_nonneg hS0 hD0) (mul_nonneg w042049 w966046), ?_⟩
  have w155282 : 10000 ≤ Θ ^ 2 := by nlinarith
  have w472762 : 0 ≤ h * Θ ^ 4 := mul_nonneg hh (by positivity)
  have w456038 : h * Θ ^ 4 * 10000 ≤ h * Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_left w155282 w472762
  have w475049 : h * 1 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hh
  have w303567 : h * Θ ^ 2 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hh
  nlinarith

theorem w459646 {N D Y C h W n ε E Θ : ℝ} (hΘ : 100 ≤ Θ) (w595136 : 0 ≤ N) (hN : N ≤ Θ ^ 451)
    (hD : D ≤ h * Θ ^ 6) (hY : 0 ≤ Y) (w819175 : 0 ≤ C) (hC : C ≤ Θ) (hh : 0 ≤ h) (w547309 : 0 ≤ W) (hW : W ≤ Θ)
    (w143865 : 0 ≤ n) (hn : n ≤ Θ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (w076856 : 0 ≤ E) (hE : E ≤ Θ) :
    N * (D - Y) + C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ h * Θ ^ 700 := by
  have w423507 : 0 ≤ Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w734003 : 0 ≤ h * Θ ^ 6 := mul_nonneg hh (by positivity)
  have p1 : N * (D - Y) ≤ Θ ^ 451 * (h * Θ ^ 6) :=
    (mul_le_mul_of_nonneg_left (by linarith) w595136).trans (mul_le_mul_of_nonneg_right hN w734003)
  have a1 : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ w143865 hn 2
  have a2 : ε * n * E ^ 2 ≤ 1 * Θ * Θ ^ 2 :=
    mul_le_mul (mul_le_mul hε hn w143865 zero_le_one) (pow_le_pow_left₀ w076856 hE 2) (sq_nonneg _) (by positivity)
  have a3 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ w650868 (by norm_num)
  have w560602 : n ^ 2 + ε * n * E ^ 2 ≤ 2 * Θ ^ 3 := by nlinarith
  have w531508 : 0 ≤ n ^ 2 + ε * n * E ^ 2 := by positivity
  have p2 : C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ Θ * h * Θ * Θ ^ 451 * (2 * Θ ^ 3) := by
    have w747348 := mul_le_mul_of_nonneg_right hC hh
    have w583709 := mul_le_mul w747348 hW w547309 (mul_nonneg w423507 hh)
    have w462446 := mul_le_mul w583709 hN w595136 (mul_nonneg (mul_nonneg w423507 hh) w423507)
    exact mul_le_mul w462446 w560602 w531508 (by positivity)
  have k : Θ ^ 457 + 2 * Θ ^ 456 ≤ Θ ^ 700 := by
    have e1 : Θ ^ 457 = Θ ^ 456 * Θ := pow_succ _ _
    have e2 : Θ ^ 458 = Θ ^ 456 * Θ ^ 2 := by ring
    have c1 : Θ ^ 456 * Θ + 2 * Θ ^ 456 ≤ Θ ^ 456 * Θ ^ 2 := by
      have : 0 ≤ Θ ^ 456 := by positivity
      have q : Θ + 2 ≤ Θ ^ 2 := by nlinarith
      calc Θ ^ 456 * Θ + 2 * Θ ^ 456 = Θ ^ 456 * (Θ + 2) := by ring
        _ ≤ Θ ^ 456 * Θ ^ 2 := mul_le_mul_of_nonneg_left q this
    have c2 : Θ ^ 458 ≤ Θ ^ 700 := pow_le_pow_right₀ w650868 (by norm_num)
    calc Θ ^ 457 + 2 * Θ ^ 456 = Θ ^ 456 * Θ + 2 * Θ ^ 456 := by rw [e1]
      _ ≤ Θ ^ 456 * Θ ^ 2 := c1
      _ = Θ ^ 458 := by ring
      _ ≤ Θ ^ 700 := c2
  have k' := mul_le_mul_of_nonneg_left k hh
  nlinarith

theorem w341186 {Θ T o s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (w637684 : Θ ^ 228 ≤ T ^ (3 / 20 : ℝ)) (w116903 : 0 ≤ o)
    (ho : o ≤ T ^ (-(13 / 20 : ℝ))) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    Θ * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤
      Θ ^ 300 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have w423507 : 0 ≤ Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w404670 : 0 < T := by linarith
  have key : ∀ x, x ≤ Θ ^ 227 * T ^ (-(13 / 20 : ℝ)) + 3 * Θ ^ 226 * T ^ (-(9 / 10 : ℝ)) →
      x ≤ T ^ (-(1 / 2 : ℝ)) := fun x hx => w822067.w595755 hΘ hT w637684 hx
  have ha0 : 0 ≤ T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w055743 : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg w404670.le _
  generalize T ^ (-(13 / 20 : ℝ)) = a at *
  generalize T ^ (-(9 / 10 : ℝ)) = b at *
  have w063682 : Θ ≤ Θ ^ 227 := le_self_pow₀ w650868 (by norm_num)
  have w956598 : 1 ≤ Θ ^ 226 := one_le_pow₀ w650868
  have w814676 : Θ ^ 227 = Θ ^ 226 * Θ := pow_succ _ _
  have w248932 : Θ * o ≤ Θ * a := mul_le_mul_of_nonneg_left ho w423507
  have w196329 : Θ * a ≤ Θ ^ 227 * a := mul_le_mul_of_nonneg_right w063682 ha0
  have hb : b ≤ Θ ^ 226 * b := by nlinarith
  have h2 : Θ * o + b + b ≤ Θ ^ 227 * a + 3 * Θ ^ 226 * b := by nlinarith
  have h3 : s * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * o + b + b) :=
    mul_le_mul_of_nonneg_right hs (by nlinarith)
  refine ⟨key _ (by linarith), key _ h2, key _ ?_, ?_⟩
  · have : Θ ^ 226 * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * a + b + b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : Θ ^ 226 * (Θ * a + b + b) = Θ ^ 227 * a + 2 * (Θ ^ 226 * b) := by rw [w814676]; ring
    nlinarith
  · have e : Θ ^ 226 * (Θ * o + b + b) = Θ ^ 227 * o + 2 * (Θ ^ 226 * b) := by rw [w814676]; ring
    have w888264 : Θ ^ 227 ≤ Θ ^ 300 := pow_le_pow_right₀ w650868 (by norm_num)
    have w182631 : 4 * Θ ^ 226 ≤ Θ ^ 227 := by rw [w814676]; nlinarith
    have w087246 : Θ ^ 227 * o ≤ Θ ^ 300 * o := mul_le_mul_of_nonneg_right w888264 w116903
    have w105579 : 4 * Θ ^ 226 * b ≤ Θ ^ 300 * b := mul_le_mul_of_nonneg_right (w182631.trans w888264) w055743
    nlinarith

theorem v591684 {n δ δ₁ η s C : ℝ} (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁) (hs : 0 ≤ s) (hη : η ≤ s)
    (hC : 600 ≤ C) :
    Real.sqrt (30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η)) ≤ Real.sqrt (C * n * (δ + δ₁ + s)) := by
  apply Real.sqrt_le_sqrt
  have hX : 0 ≤ n * (δ + δ₁ + s) := mul_nonneg hn (by linarith)
  have w456038 : 30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η) ≤ 480 * (n * (δ + δ₁ + s)) := by
    have : 2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η ≤ 16 * (δ + δ₁ + s) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hn]
  have w475049 : 480 * (n * (δ + δ₁ + s)) ≤ C * (n * (δ + δ₁ + s)) := mul_le_mul_of_nonneg_right (by linarith) hX
  calc _ ≤ 480 * (n * (δ + δ₁ + s)) := w456038
    _ ≤ C * (n * (δ + δ₁ + s)) := w475049
    _ = C * n * (δ + δ₁ + s) := by ring

theorem w427422 {Θ T N s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (w290395 : Θ ^ 460 ≤ T ^ (1 / 2000 : ℝ)) (w595136 : 0 ≤ N)
    (hN : N ≤ Θ ^ 451) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    N ≤ T ^ (1 / 2000 : ℝ) ∧ (Θ ^ 18) ^ 13 * s ≤ Θ ^ 700 ∧ (Θ ^ 18) ^ 11 * N ≤ Θ ^ 700 ∧
      2 * N * T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  have w650868 : 1 ≤ Θ := by linarith
  have w404670 : 0 < T := by linarith
  have w662286 : Θ ^ 451 ≤ Θ ^ 460 := pow_le_pow_right₀ w650868 (by norm_num)
  refine ⟨hN.trans (w662286.trans w290395), ?_, ?_, ?_⟩
  · rw [← pow_mul]
    calc Θ ^ (18 * 13) * s ≤ Θ ^ (18 * 13) * Θ ^ 226 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = Θ ^ 460 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ w650868 (by norm_num)
  · rw [← pow_mul]
    calc Θ ^ (18 * 11) * N ≤ Θ ^ (18 * 11) * Θ ^ 451 := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = Θ ^ 649 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ w650868 (by norm_num)
  · have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) * T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]; norm_num
    have w565137 : Θ ^ 452 = Θ ^ 451 * Θ := pow_succ _ _
    have w456038 : 2 * N ≤ Θ ^ 452 := by
      have : 0 ≤ Θ ^ 451 := by positivity
      nlinarith
    have w475049 : Θ ^ 452 ≤ T ^ (1 / 2000 : ℝ) := (pow_le_pow_right₀ w650868 (by norm_num)).trans w290395
    have w303567 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [e]
    exact mul_le_mul_of_nonneg_right (w456038.trans (w475049.trans w303567)) (inv_nonneg.mpr w404670.le)

theorem w929607 {U t Θ : ℝ} (hΘ : 100 ≤ Θ) (ht : Θ ^ 9 ≤ t) (w721042 : t / 8 ≤ U) (w315701 : U ≤ t / 4) :
    t / 32 ≤ U ∧ U ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ ∧ U - 3 * Θ ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ - Θ ^ 6 ∧
      U - 3 * Θ - Θ ^ 6 ≤ t / 2 ∧ U ≤ t := by
  have w650868 : 1 ≤ Θ := by linarith
  have w089285 : Θ ^ 9 = Θ ^ 8 * Θ := pow_succ _ _
  have w376869 : 100 * Θ ^ 8 ≤ Θ ^ 9 := by
    rw [w089285]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 8]
  have w456038 : Θ ≤ Θ ^ 8 := le_self_pow₀ w650868 (by norm_num)
  have w629055 : Θ ^ 6 ≤ Θ ^ 8 := pow_le_pow_right₀ w650868 (by norm_num)
  have w450000 : 0 ≤ Θ ^ 6 := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem w163333 {D h T₁ Q C E n : ℝ} (hh : 0 ≤ h) (hT₁ : 0 ≤ T₁) (hQ : 1 ≤ Q) (hE : 0 ≤ E) (hn : 1 ≤ n)
    (hC : 0 ≤ C) (w202375 : D + h ≤ T₁ + C * h * Q * (E + n ^ 2)) :
    max D 0 + h ≤ T₁ + (C + 600) * h * Q * (E + n ^ 2) := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have w015511 : 1 ≤ Q * (E + n ^ 2) := by nlinarith
  have k : h ≤ h * (Q * (E + n ^ 2)) := by nlinarith
  have w450000 : 0 ≤ C * (h * (Q * (E + n ^ 2))) := mul_nonneg hC (by nlinarith)
  have e1 : C * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) := by ring
  have e2 : (C + 600) * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) + 600 * (h * (Q * (E + n ^ 2))) := by
    ring
  rcases le_total D 0 with hD | hD
  · rw [max_eq_right hD]; nlinarith
  · rw [max_eq_left hD]; nlinarith

end w920300.v468098.w167928.w306123
