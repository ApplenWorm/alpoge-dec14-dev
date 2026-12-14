module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace w920300.w196431.w806347


theorem w786346 {G A ρ o w809109 θ e κ c : ℝ} (hG : 7 ≤ G) (hA : 1 ≤ A) (w467323 : A ≤ G) (hρ : 2 ≤ ρ)
    (w405464 : ρ ≤ G) (ho : 0 < o) (w669503 : G⁻¹ ≤ o) (w283694 : o ≤ ρ⁻¹) (w916902 : 100 ≤ w809109) (hθ : 0 < θ)
    (w002545 : θ ≤ ρ) (w003906 : θ ≤ 4 * w809109 * o) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hX : e + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4) (hc : 300 ≤ c) :
    let t := G ^ 6; let r := 2 * G ^ 2; let r' := 4 * G ^ 7; let ε := (100 * G ^ 3)⁻¹
    let γ := c * w809109 * ρ ^ 2 * o
    (A * ρ) ^ 2 / (2 * t) + (e + κ) + 8 * A * ρ * θ ≤ A * γ ∧
    r * √(2 * (e + κ)) + ε + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    (A * (ρ + θ) + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + A * θ * (20 * ρ + 10 * θ) ≤ A * γ ∧
    2 * ρ * (e + 2 * θ) ≤ γ ∧
    2 * ρ * ((ρ + θ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1)) ≤ γ := by
  intro t r r' ε γ
  have ht : t = G ^ 6 := rfl
  have hr : r = 2 * G ^ 2 := rfl
  have hr' : r' = 4 * G ^ 7 := rfl
  have hε : ε = (100 * G ^ 3)⁻¹ := rfl
  have hγ : γ = c * w809109 * ρ ^ 2 * o := rfl
  clear_value t r r' ε γ
  subst ht hr hr' hε hγ
  have w736210 : 0 < G := by linarith
  have w671926 : 0 < A := by linarith
  have w401770 : 0 < ρ := by linarith
  have w628739 : 0 < w809109 := by linarith
  have w594300 : θ ≤ G := w002545.trans w405464
  have w816346 : 0 < 2 * G ^ 6 := by have := pow_pos w736210 6; linarith
  have h7 : 1 ≤ G ^ 7 := one_le_pow₀ (by linarith)
  have w633919 : 7 * G ≤ G ^ 2 := by linarith [mul_le_mul_of_nonneg_right hG w736210.le]
  obtain ⟨u, w657862⟩ : ∃ u : ℝ, u = G⁻¹ := ⟨_, rfl⟩
  rw [← w657862] at w669503
  have hu0 : 0 < u := by rw [w657862]; exact inv_pos.mpr w736210
  have hu : G * u = 1 := by rw [w657862]; exact mul_inv_cancel₀ w736210.ne'
  have w462571 : ∀ n : ℕ, (G * u) ^ n = 1 := fun n => by rw [hu, one_pow]
  have w978091 : 7 * u ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hG hu0.le]
  have hu1 : u ≤ 1 := by linarith
  have hu2 : u ^ 2 ≤ u := by linarith [mul_le_mul_of_nonneg_left hu1 hu0.le]
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have w532648 : 0 < u ^ 3 := pow_pos hu0 3
  have w989686 : (100 * G ^ 3)⁻¹ = u ^ 3 / 100 := by rw [w657862]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = u ^ 9 / 200 := ⟨_, rfl⟩
  have w849748 : (200 * G ^ 9)⁻¹ = δ := by rw [hδ, w657862]; ring
  rw [w849748] at hX
  have w522544 : 0 < δ := by rw [hδ]; exact div_pos (pow_pos hu0 9) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have := pow_le_one₀ (n := 9) hu0.le hu1
    rw [hδ]; linarith
  have w525843 : δ ≤ u ^ 2 := by
    have := pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 2 ≤ 9)
    rw [hδ]; linarith [pow_pos hu0 9]
  have hδ2 : δ ^ 2 ≤ δ := by linarith [mul_le_mul_of_nonneg_left hδ1 w522544.le]
  have w804162 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one w522544.le hδ1 (by norm_num)
  have w966046 : 0 ≤ e + 2 * κ := by linarith
  have w650220 : e + 2 * κ ≤ δ ^ 2 := hX.trans w804162
  have w027657 : G * δ = u ^ 8 / 200 := by rw [hδ]; linear_combination u ^ 8 / 200 * w462571 1
  have w832844 : G ^ 2 * δ = u ^ 7 / 200 := by rw [hδ]; linear_combination u ^ 7 / 200 * w462571 2
  have w120462 : G ^ 6 * δ = u ^ 3 / 200 := by rw [hδ]; linear_combination u ^ 3 / 200 * w462571 6
  have w998739 : G ^ 7 * δ = u ^ 2 / 200 := by rw [hδ]; linear_combination u ^ 2 / 200 * w462571 7
  have w623042 : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have w369143 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hS0 : 0 ≤ √(2 * (e + κ)) := Real.sqrt_nonneg _
  have w221876 : 0 ≤ √(e + 2 * κ) := Real.sqrt_nonneg _
  have hR : √(e + 2 * κ) ≤ δ :=
    calc √(e + 2 * κ) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt w650220
      _ = δ := Real.sqrt_sq w522544.le
  have hS : √(2 * (e + κ)) ≤ 2 * δ :=
    calc √(2 * (e + κ)) ≤ √((2 * δ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      _ = 2 * δ := Real.sqrt_sq (by linarith)
  have w597482 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg w966046 _
  have hY : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ δ :=
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ (δ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow w966046 hX (by norm_num)
      _ = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul w522544.le]; norm_num
  have hQ : √(4 * G ^ 7 + 1) ≤ 3 * G ^ 4 :=
    calc √(4 * G ^ 7 + 1) ≤ √((3 * G ^ 4) ^ 2) := Real.sqrt_le_sqrt (by
          linarith [mul_le_mul_of_nonneg_left hG (by linarith : (0:ℝ) ≤ G ^ 7)])
      _ = 3 * G ^ 4 := Real.sqrt_sq (by positivity)
  have w721339 : (A * ρ) ^ 2 / (2 * G ^ 6) ≤ u ^ 2 / 2 := by
    have w583792 : A * ρ ≤ G * G := mul_le_mul w467323 w405464 w401770.le w736210.le
    have h := mul_le_mul w583792 w583792 (mul_pos w671926 w401770).le (mul_pos w736210 w736210).le
    rw [div_le_iff₀ w816346, show u ^ 2 / 2 * (2 * G ^ 6) = G ^ 4 by
      linear_combination G ^ 4 * w462571 2]
    linarith
  have w245263 : e + κ ≤ u ^ 2 := by linarith
  have w408201 : κ ≤ u ^ 2 := by linarith
  have w600132 : u ^ 3 / 100 ≤ u ^ 2 := by linarith
  have w369366 : 2 * G ^ 2 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ 2 * G ^ 2)
    linarith
  have w915629 : 2 * (4 * G ^ 7 + 1) * √(e + 2 * κ) ≤ u ^ 2 := by
    have h := mul_le_mul (show 4 * G ^ 7 + 1 ≤ 5 * G ^ 7 by linarith) hR w221876 (by linarith)
    linarith
  have w795948 : 4 * G ^ 7 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ 4 * G ^ 7 by linarith)
    linarith
  have w481528 : (A * (ρ + θ) + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h1 : A * (ρ + θ) ≤ G * (2 * G) := mul_le_mul w467323 (by linarith) (by linarith) w736210.le
    have h0 : 0 ≤ A * (ρ + θ) + 2 * G ^ 2 := by
      linarith [mul_nonneg w671926.le (by linarith : (0:ℝ) ≤ ρ + θ), sq_nonneg G]
    have hb : A * (ρ + θ) + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ w816346, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * w462571 2]
    linarith
  have w478872 : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h0 : 0 ≤ ρ + θ + 2 * G ^ 2 := by linarith [sq_nonneg G]
    have hb : ρ + θ + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ w816346, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * w462571 2]
    linarith
  have w391786 : 5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ u ^ 2 := by
    have h := mul_le_mul hQ hY w597482 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 10 * G ^ 2 by positivity)
    linarith
  have w303157 : (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) ≤ u ^ 2 := by
    have hb : 2 * G ^ 2 + 2 * (ρ + θ) ≤ 3 * G ^ 2 := by linarith
    have h := mul_le_mul hb hS hS0 (by positivity)
    linarith
  have w022695 : 2 * ρ * e ≤ u ^ 2 := by
    have h := mul_le_mul w405464 (show e ≤ δ by linarith) he w736210.le
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = w809109 * ρ ^ 2 * o := ⟨_, rfl⟩
  have w029894 : c * w809109 * ρ ^ 2 * o = c * K := by rw [hK]; ring
  rw [w989686, w029894]
  have w347544 : 400 ≤ w809109 * ρ ^ 2 := by
    linarith [mul_le_mul w916902 (show (4:ℝ) ≤ ρ ^ 2 by linarith [mul_le_mul hρ hρ (by norm_num) w401770.le]) (by norm_num) w628739.le]
  have hKu : 400 * u ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right w347544 hu0.le
    have h2 := mul_le_mul_of_nonneg_left w669503 (mul_nonneg w628739.le (sq_nonneg ρ))
    rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  have w820029 : ρ * θ ≤ 2 * K := by
    have h1 := mul_le_mul_of_nonneg_left w003906 w401770.le
    have h2 := mul_le_mul_of_nonneg_right hρ (mul_nonneg (mul_nonneg w628739.le w401770.le) ho.le)
    rw [hK]; linarith
  have w237952 : ρ ^ 2 * θ ≤ 4 * K := by
    have h1 := mul_le_mul_of_nonneg_left w003906 (sq_nonneg ρ)
    rw [hK]; linarith
  have w232930 : θ ^ 2 ≤ ρ * θ := by linarith [mul_le_mul_of_nonneg_right w002545 hθ.le]
  have w175074 : ρ * θ ^ 2 ≤ ρ ^ 2 * θ := by linarith [mul_le_mul_of_nonneg_left w232930 w401770.le]
  have w452678 : A * (ρ * θ) ≤ A * (2 * K) := mul_le_mul_of_nonneg_left w820029 w671926.le
  have w203917 : A * θ ^ 2 ≤ A * (2 * K) := mul_le_mul_of_nonneg_left (w232930.trans w820029) w671926.le
  have hAK : K ≤ A * K := by linarith [mul_le_mul_of_nonneg_right hA hK0]
  have w982931 : 300 * K ≤ c * K := mul_le_mul_of_nonneg_right hc hK0
  have w655964 : 300 * (A * K) ≤ A * (c * K) := by
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg w671926.le hK0)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hB : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) + 4 * (u ^ 3 / 100) +
      5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1) ≤
      15 * u ^ 2 + 10 * θ * (ρ + θ + 1) := by linarith
  have w911673 := mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 2 * ρ)
  have w802510 : ρ * u ^ 2 ≤ u := by
    have h := mul_le_mul_of_nonneg_right w405464 (sq_nonneg u)
    linarith [show G * u ^ 2 = u by linear_combination u * hu]
  linarith

end w920300.w196431.w806347
