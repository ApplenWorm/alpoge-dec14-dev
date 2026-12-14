module
public import P.M49100
public import P.M82979

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w851196

theorem w990658 {x w328809 C' a' b : ℝ} {n κ N : ℕ} (hx : 2 ≤ x) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ x) (w186227 : 0 ≤ w328809)
    (hκ : (κ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * w328809)) (hN : (N : ℝ) ≤ x ^ a') (hC' : 0 < C') (w792233 : C' ≤ x)
    (hb : 2 * w328809 + |a'| + 14 ≤ b) :
    (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)) : ℝ) ≤ x ^ b ∧
      (n : ℝ) ^ 2 * Real.sqrt (Fintype.card ((Fin κ × Fin N) × Fin (n + 1))) ≤ x ^ b ∧
      C' * (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)) : ℝ) * n ^ 2 * Real.log n ≤ x ^ b ∧
      C' * n * Real.log n ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have w857491 : ∀ e f : ℝ, x ^ e * x ^ f = x ^ (e + f) := fun e f => (Real.rpow_add hx0 e f).symm
  have mono : ∀ e f : ℝ, e ≤ f → x ^ e ≤ x ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w282104 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : Real.log n ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w262360 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg w282104
  have w572816 : (κ : ℝ) ≤ x ^ (2 * w328809 + 1) := by
    rw [← w857491, Real.rpow_one]
    calc (κ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * w328809) := hκ
      _ ≤ x * x ^ (2 * w328809) := mul_le_mul hx (Real.rpow_le_rpow w143865 hn (by linarith)) (by positivity) hx0.le
      _ = x ^ (2 * w328809) * x := mul_comm _ _
  have w374197 : (N : ℝ) ≤ x ^ |a'| := hN.trans (mono _ _ (le_abs_self a'))
  have hn2 : (n : ℝ) + 1 ≤ x ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hM : (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)) : ℝ) ≤ x ^ (2 * w328809 + |a'| + 3) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (κ : ℝ) * N * (n + 1) ≤ x ^ (2 * w328809 + 1) * x ^ |a'| * x ^ (2 : ℝ) := by gcongr
      _ = x ^ (2 * w328809 + |a'| + 3) := by rw [w857491, w857491]; congr 1; ring
  have hM1 : (1 : ℝ) ≤ x ^ (2 * w328809 + |a'| + 3) := Real.one_le_rpow hx1 (by positivity)
  refine ⟨hM.trans (mono _ _ (by linarith)), ?_, ?_, ?_⟩
  · have hs : Real.sqrt (Fintype.card ((Fin κ × Fin N) × Fin (n + 1))) ≤ x ^ (2 * w328809 + |a'| + 3) := by
      calc _ ≤ Real.sqrt ((x ^ (2 * w328809 + |a'| + 3)) ^ 2) := Real.sqrt_le_sqrt (hM.trans (by nlinarith))
        _ = x ^ (2 * w328809 + |a'| + 3) := Real.sqrt_sq (by positivity)
    calc (n : ℝ) ^ 2 * Real.sqrt (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)))
          ≤ x ^ (2 : ℝ) * x ^ (2 * w328809 + |a'| + 3) := by rw [Real.rpow_two]; gcongr
      _ = x ^ (2 * w328809 + |a'| + 5) := by rw [w857491]; congr 1; ring
      _ ≤ x ^ b := mono _ _ (by linarith)
  · calc C' * (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)) : ℝ) * n ^ 2 * Real.log n
          ≤ x ^ (1 : ℝ) * x ^ (2 * w328809 + |a'| + 3) * x ^ (2 : ℝ) * x ^ (1 : ℝ) := by
          rw [Real.rpow_one, Real.rpow_two]; gcongr
      _ = x ^ (2 * w328809 + |a'| + 7) := by rw [w857491, w857491, w857491]; congr 1; ring
      _ ≤ x ^ b := mono _ _ (by linarith)
  · calc C' * n * Real.log n ≤ x ^ (1 : ℝ) * x ^ (1 : ℝ) * x ^ (1 : ℝ) := by
          rw [Real.rpow_one]; gcongr
      _ = x ^ (3 : ℝ) := by rw [w857491, w857491]; norm_num
      _ ≤ x ^ b := mono _ _ (by linarith [abs_nonneg a'])

theorem w344898 {x w328809 C C₁ b₀ : ℝ} {n P h₀ : ℕ} (hx : 3 ≤ x) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ x) (w186227 : 0 ≤ w328809)
    (hC : 0 ≤ C) (w660189 : C ≤ x) (hP : (P : ℝ) ≤ 2 * |C₁| + 4) (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P)
    (hb₀ : w328809 + 2 * |C₁| + 8 ≤ b₀) :
    C * n * Real.log n ≤ x ^ b₀ ∧ (2 : ℝ) ^ h₀ ≤ x ^ b₀ ∧ Real.exp 1 * (n : ℝ) ^ w328809 ≤ x ^ b₀ := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have w857491 : ∀ e f : ℝ, x ^ e * x ^ f = x ^ (e + f) := fun e f => (Real.rpow_add hx0 e f).symm
  have mono : ∀ e f : ℝ, e ≤ f → x ^ e ≤ x ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w282104 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : Real.log n ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w262360 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg w282104
  refine ⟨?_, ?_, ?_⟩
  · calc C * n * Real.log n ≤ x ^ (1 : ℝ) * x ^ (1 : ℝ) * x ^ (1 : ℝ) := by
          rw [Real.rpow_one]; gcongr
      _ = x ^ (3 : ℝ) := by rw [w857491, w857491]; norm_num
      _ ≤ x ^ b₀ := mono _ _ (by linarith [abs_nonneg C₁])
  · have w683593 : (n : ℝ) ^ P ≤ x ^ (P : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ w143865 hn P
    calc (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P := h2
      _ ≤ x ^ (1 : ℝ) * x ^ (P : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul (by linarith) w683593 (by positivity) hx0.le
      _ = x ^ ((P : ℝ) + 1) := by rw [w857491]; congr 1; ring
      _ ≤ x ^ b₀ := mono _ _ (by linarith)
  · calc Real.exp 1 * (n : ℝ) ^ w328809 ≤ x ^ (1 : ℝ) * x ^ w328809 := by
          rw [Real.rpow_one]
          exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) (Real.rpow_le_rpow w143865 hn w186227) (by positivity) hx0.le
      _ = x ^ (w328809 + 1) := by rw [w857491]; congr 1; ring
      _ ≤ x ^ b₀ := mono _ _ (by linarith [abs_nonneg C₁])

theorem v728609 {x w328809 a' b C₁ : ℝ} {n κ w219439 P h₀ N : ℕ} (hx : 2 ≤ x) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ x)
    (w186227 : 0 ≤ w328809) (hb : 0 ≤ b) (hκ : (κ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * w328809)) (w285842 : (w219439 : ℝ) ≤ x ^ a')
    (hP : (P : ℝ) ≤ 2 * |C₁| + 4) (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (hN : (N : ℝ) ≤ (x ^ b) ^ 1000 + 1) :
    (Fintype.card (Fin N × w949598 (Fin κ × Fin w219439) (1 / 20) n h₀) : ℝ) ≤
      x ^ (1000 * b + 2 * w328809 + |a'| + 2 * |C₁| + 20) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have w857491 : ∀ e f : ℝ, x ^ e * x ^ f = x ^ (e + f) := fun e f => (Real.rpow_add hx0 e f).symm
  have mono : ∀ e f : ℝ, e ≤ f → x ^ e ≤ x ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := w237913 (Fin κ × Fin w219439) (1 / 20) n h₀
  rw [w482795] at h
  have h' : (Fintype.card (w949598 (Fin κ × Fin w219439) (1 / 20) n h₀) : ℝ) ≤
      (κ : ℝ) * w219439 * ((1200 * n + 1) * 2 ^ h₀) := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  have hR : (Fintype.card (Fin N × w949598 (Fin κ × Fin w219439) (1 / 20) n h₀) : ℝ) ≤
      (N : ℝ) * ((κ : ℝ) * w219439 * ((1200 * n + 1) * 2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg N)
  have hxb : (x ^ b) ^ 1000 = x ^ (1000 * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hN2 : (N : ℝ) ≤ x ^ (1000 * b + 1) := by
    have h1 : (1 : ℝ) ≤ x ^ (1000 * b) := Real.one_le_rpow hx1 (by positivity)
    rw [← w857491, Real.rpow_one]; rw [hxb] at hN; nlinarith
  have w572816 : (κ : ℝ) ≤ x ^ (2 * w328809 + 1) := by
    rw [← w857491, Real.rpow_one]
    calc (κ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * w328809) := hκ
      _ ≤ x * x ^ (2 * w328809) := mul_le_mul hx (Real.rpow_le_rpow w143865 hn (by linarith)) (by positivity) hx0.le
      _ = x ^ (2 * w328809) * x := mul_comm _ _
  have w830236 : (w219439 : ℝ) ≤ x ^ |a'| := w285842.trans (mono _ _ (le_abs_self a'))
  have w279601 : 1200 * (n : ℝ) + 1 ≤ x ^ (12 : ℝ) := by
    have e : x ^ (12 : ℝ) = x ^ 11 * x := by
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have w206190 : (2 : ℝ) ^ 11 ≤ x ^ 11 := pow_le_pow_left₀ (by norm_num) hx 11
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right w206190 hx0.le]
  have w322482 : (2 : ℝ) ^ h₀ ≤ x ^ ((P : ℝ) + 1) := by
    have w683593 : (n : ℝ) ^ P ≤ x ^ (P : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ w143865 hn P
    rw [← w857491, Real.rpow_one]
    calc (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P := h2
      _ ≤ x ^ (P : ℝ) * x := by nlinarith [Real.rpow_nonneg hx0.le (P : ℝ)]
  calc _ ≤ (N : ℝ) * ((κ : ℝ) * w219439 * ((1200 * n + 1) * 2 ^ h₀)) := hR
    _ ≤ x ^ (1000 * b + 1) * (x ^ (2 * w328809 + 1) * x ^ |a'| * (x ^ (12 : ℝ) * x ^ ((P : ℝ) + 1))) := by
        gcongr
    _ = x ^ (1000 * b + 1 + (2 * w328809 + 1 + |a'| + (12 + ((P : ℝ) + 1)))) := by
        rw [w857491 (12 : ℝ), w857491 (2 * w328809 + 1), w857491 (2 * w328809 + 1 + |a'|), w857491 (1000 * b + 1)]
    _ ≤ _ := mono _ _ (by linarith)

theorem w280611 {x K C₁ C₀ Ab η : ℝ} {n P h₀ : ℕ} (hx : 1 ≤ x) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ x) (hK : 1 ≤ K)
    (w379275 : 10 * K ≤ n) (hP : 2 * |C₁| + 3 ≤ (P : ℝ)) (hP' : (P : ℝ) ≤ 2 * |C₁| + 4)
    (h1 : (n : ℝ) ^ P ≤ 2 ^ h₀) (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (hC₀ : 8 * |C₁| + 28 ≤ C₀) (w914168 : C₀ ≤ Ab)
    (hη : 0 < η) (w872672 : η ≤ x ^ (-(2 * Ab))) :
    K * (2 ^ h₀ * Real.sqrt (n * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η)) + Real.sqrt (n / 2 ^ h₀)) ≤
      (n : ℝ) ^ (-|C₁|) := by
  have w282104 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w143865 : (0 : ℝ) < n := by linarith
  have hx0 : 0 < x := by linarith
  have w857491 : ∀ e f : ℝ, (n : ℝ) ^ e * (n : ℝ) ^ f = (n : ℝ) ^ (e + f) := fun e f => (Real.rpow_add w143865 e f).symm
  have mono : ∀ e f : ℝ, e ≤ f → (n : ℝ) ^ e ≤ (n : ℝ) ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le w282104 h
  have hδ : x ^ (-Ab) ≤ (n : ℝ) ^ (-C₀) :=
    (Real.rpow_le_rpow_of_nonpos w143865 hn (by linarith [abs_nonneg C₁])).trans (mono _ _ (by linarith))
  have w428549 : Real.sqrt η ≤ (n : ℝ) ^ (-C₀) := by
    have : Real.sqrt η ≤ x ^ (-Ab) := by
      calc Real.sqrt η ≤ Real.sqrt (x ^ (-(2 * Ab))) := Real.sqrt_le_sqrt w872672
        _ = x ^ (-Ab) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
    exact this.trans hδ
  have e0 : (n : ℝ) * (n : ℝ) ^ (-C₀) = (n : ℝ) ^ (1 + -C₀) := by rw [← w857491, Real.rpow_one]
  have hp : 0 ≤ (n : ℝ) ^ (1 + -C₀) := Real.rpow_nonneg w143865.le _
  have hS : (n : ℝ) * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η) ≤ 4 * (n : ℝ) ^ (1 + -C₀) := by
    have : (n : ℝ) * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η) ≤ (n : ℝ) * (3 * (n : ℝ) ^ (-C₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) w143865.le
    nlinarith
  have hsq : Real.sqrt ((n : ℝ) * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η)) ≤
      2 * (n : ℝ) ^ ((1 + -C₀) / 2) := by
    calc _ ≤ Real.sqrt (4 * (n : ℝ) ^ (1 + -C₀)) := Real.sqrt_le_sqrt hS
      _ = 2 * (n : ℝ) ^ ((1 + -C₀) / 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          Real.sqrt_eq_rpow, ← Real.rpow_mul w143865.le]
        congr 2; ring
  have w683593 : (n : ℝ) ^ P = (n : ℝ) ^ (P : ℝ) := (Real.rpow_natCast _ _).symm
  have hA : (2 : ℝ) ^ h₀ * Real.sqrt ((n : ℝ) * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η)) ≤
      4 * (n : ℝ) ^ (-|C₁| - 1) := by
    calc _ ≤ (2 * (n : ℝ) ^ (P : ℝ)) * (2 * (n : ℝ) ^ ((1 + -C₀) / 2)) := by
          rw [← w683593]; exact mul_le_mul h2 hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * (n : ℝ) ^ ((P : ℝ) + (1 + -C₀) / 2) := by rw [← w857491]; ring
      _ ≤ 4 * (n : ℝ) ^ (-|C₁| - 1) :=
          mul_le_mul_of_nonneg_left (mono _ _ (by linarith [abs_nonneg C₁])) (by norm_num)
  have hB : Real.sqrt ((n : ℝ) / 2 ^ h₀) ≤ (n : ℝ) ^ (-|C₁| - 1) := by
    calc _ ≤ Real.sqrt ((n : ℝ) ^ (1 - (P : ℝ))) := by
          apply Real.sqrt_le_sqrt
          rw [Real.rpow_sub w143865, Real.rpow_one, ← w683593]
          exact div_le_div_of_nonneg_left w143865.le (pow_pos w143865 P) h1
      _ = (n : ℝ) ^ ((1 - (P : ℝ)) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w143865.le]; congr 1; ring
      _ ≤ _ := mono _ _ (by linarith [abs_nonneg C₁])
  have e1 : (n : ℝ) ^ (-|C₁| - 1) = (n : ℝ) ^ (-|C₁|) / n := by
    rw [Real.rpow_sub w143865, Real.rpow_one]
  have hq : 0 ≤ (n : ℝ) ^ (-|C₁|) := Real.rpow_nonneg w143865.le _
  calc K * (_ + _) ≤ K * (4 * (n : ℝ) ^ (-|C₁| - 1) + (n : ℝ) ^ (-|C₁| - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by linarith)
    _ = (5 * K / n) * (n : ℝ) ^ (-|C₁|) := by rw [e1]; ring
    _ ≤ 1 * (n : ℝ) ^ (-|C₁|) := by
        apply mul_le_mul_of_nonneg_right _ hq
        rw [div_le_one w143865]; linarith
    _ = _ := one_mul _

theorem w024038 {x K C₁ A Ab η : ℝ} {n P h₀ : ℕ} (hx : 1 ≤ x) (hK : 0 ≤ K) (hKx : 4 * K ≤ x) (hn : (n : ℝ) ≤ x)
    (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (hP' : (P : ℝ) ≤ 2 * |C₁| + 4) (w914168 : |A| + 8 * |C₁| + 28 ≤ Ab)
    (hη : 0 < η) (w872672 : η ≤ x ^ (-(2 * Ab))) :
    K * 2 ^ h₀ * (x ^ (-Ab) + Real.sqrt η) ≤ x ^ (-|A|) := by
  have hx0 : 0 < x := by linarith
  have mono : ∀ e f : ℝ, e ≤ f → x ^ e ≤ x ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hx h
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w428549 : Real.sqrt η ≤ x ^ (-Ab) := by
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-(2 * Ab))) := Real.sqrt_le_sqrt w872672
      _ = x ^ (-Ab) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have w322482 : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (P : ℝ) := by
    have w683593 : (n : ℝ) ^ P ≤ x ^ (P : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ w143865 hn P
    linarith
  have hxA : 0 ≤ x ^ (-Ab) := Real.rpow_nonneg hx0.le _
  have hxP : 0 ≤ x ^ (P : ℝ) := Real.rpow_nonneg hx0.le _
  calc K * 2 ^ h₀ * (x ^ (-Ab) + Real.sqrt η) ≤ K * (2 * x ^ (P : ℝ)) * (2 * x ^ (-Ab)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left w322482 hK) (by linarith) (by positivity) (by positivity)
    _ = (4 * K) * (x ^ (P : ℝ) * x ^ (-Ab)) := by ring
    _ = (4 * K) * x ^ ((P : ℝ) + -Ab) := by rw [Real.rpow_add hx0]
    _ ≤ x * x ^ ((P : ℝ) + -Ab) := mul_le_mul_of_nonneg_right hKx (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 + ((P : ℝ) + -Ab)) := by rw [Real.rpow_add hx0 1, Real.rpow_one]
    _ ≤ x ^ (-|A|) := mono _ _ (by linarith [abs_nonneg C₁])

end w920300.v468098.w784141.w851196
