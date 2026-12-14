module
public import P.M49040
public import P.M92779
public import P.M82098
public import P.M79310
public import P.M87147
public import P.M26011
public import P.M71638
public import P.M58795
public import P.M40657
public import P.M81450

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w929060.w863825 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {Λ : w143928 K} {ζ ζ' : w628217 Λ M} (n : ℕ) (hn : 0 < n)
    (f : OnePoint K → OnePoint K)
    (w275348 : ∀ s z, w628217.v748064 s ((n : ℝ≥0) • z) ζ' = (n : ℝ) * w628217.v748064 (f s) z ζ)
    {s s' : OnePoint K} (hs : f s = s') (z : M.F) (Lv : ℝ≥0) (m o : ℝ)
    (h : ((Lv / n : ℝ≥0) : ℝ) * m - o ≤ w628217.v748064 s' ((Lv / n) • z) ζ) :
    (Lv : ℝ) * m - n * o ≤ w628217.v748064 s (Lv • z) ζ' := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : Lv • z = (n : ℝ≥0) • ((Lv / n) • z) := by rw [smul_smul, mul_div_cancel₀ _ hn']
  rw [hz, w275348, hs]
  have w143865 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * ((Lv / n : ℝ≥0) : ℝ) = Lv := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h3 : (n : ℝ) * (((Lv / n : ℝ≥0) : ℝ) * m - o) = Lv * m - n * o := by
    rw [mul_sub, ← mul_assoc, hc]
  linarith

theorem w929060.w408000 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) :
    Real.log (1 + h) ≤ T ^ 2 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w619322 : 1 ≤ T ^ 62 := one_le_pow₀ w857782
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 63 = T * T ^ 62 := by ring
    rw [this]; nlinarith
  have h2 : Real.log (1 + h) ≤ 63 * Real.log T := by
    have e : Real.log (T ^ 63) = 63 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log (by linarith) h1
  have h3 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (show 0 < T by linarith); linarith
  nlinarith

theorem w929060.w246497 {a Z : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ Z) (w512847 : 1 ≤ Z) : a ≤ Z := by
  nlinarith

theorem w929060.v524025 {x w048350 w314287 w647341 w429232 β θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (w081952 : 1 ≤ w048350) (w595136 : 0 ≤ w314287)
    (w416294 : 0 ≤ w647341) (hN : w314287 ≤ w048350) (hU : w647341 ≤ w048350) (w814361 : 0 < β) (w524668 : β ≤ w429232) (hθ : 0 ≤ θ) :
    x ^ 2 * (w314287 + w647341) / 2 + 12 * (w429232 * (w048350 + 1) * x ^ 8 + 20 * w048350 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * w429232) +
        2 * ((w048350 + 1) * x ^ 8) / x ^ 2 ≤ 10 ^ 6 * w048350 ^ (10 ^ 6 : ℝ) * (θ + x) ^ ((1 : ℝ) / 8) := by
  have ha0 : 0 < w429232 := by linarith
  have hxk : ∀ k : ℕ, k ≠ 0 → x ^ k ≤ x := fun k hk => pow_le_of_le_one hx0.le hx1 hk
  have w934531 : w048350 ≤ w048350 ^ 3 := le_self_pow₀ w081952 (by norm_num)
  have t1 : x ^ 2 * (w314287 + w647341) / 2 ≤ w048350 ^ 3 * x := by
    have h := mul_le_mul (hxk 2 (by norm_num)) (show w314287 + w647341 ≤ 2 * w048350 by linarith) (by linarith) hx0.le
    nlinarith
  have t2 : 12 * (w429232 * (w048350 + 1) * x ^ 8 + 20 * w048350 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * w429232) ≤
      12 * (w048350 + 1) * x ^ 4 + 240 * w048350 ^ 3 * x ^ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 20 * w048350 ^ 3 * β * x ^ 20 ≤ 20 * w048350 ^ 3 * w429232 * x ^ 20 := by
      have := mul_le_mul_of_nonneg_left w524668 (by positivity : (0 : ℝ) ≤ 20 * w048350 ^ 3 * x ^ 20)
      linarith
    have e1 : (12 * (w048350 + 1) * x ^ 4 + 240 * w048350 ^ 3 * x ^ 16) * ((x ^ 2) ^ 2 * w429232) =
        12 * (w429232 * (w048350 + 1) * x ^ 8) + 12 * (20 * w048350 ^ 3 * w429232 * x ^ 20) := by ring
    rw [e1]
    linarith
  have w823203 : 2 * ((w048350 + 1) * x ^ 8) / x ^ 2 = 2 * (w048350 + 1) * x ^ 6 := by
    rw [div_eq_iff (by positivity)]
    ring
  have w747348 : 12 * (w048350 + 1) * x ^ 4 ≤ 24 * w048350 ^ 3 * x := by
    have := mul_le_mul (show w048350 + 1 ≤ 2 * w048350 ^ 3 by linarith) (hxk 4 (by norm_num)) (by positivity) (by linarith)
    linarith
  have w583709 : 240 * w048350 ^ 3 * x ^ 16 ≤ 240 * w048350 ^ 3 * x := by
    have := mul_le_mul_of_nonneg_left (hxk 16 (by norm_num)) (by positivity : (0 : ℝ) ≤ 240 * w048350 ^ 3)
    linarith
  have w462446 : 2 * (w048350 + 1) * x ^ 6 ≤ 4 * w048350 ^ 3 * x := by
    have := mul_le_mul (show w048350 + 1 ≤ 2 * w048350 ^ 3 by linarith) (hxk 6 (by norm_num)) (by positivity) (by linarith)
    linarith
  have hsum : x ^ 2 * (w314287 + w647341) / 2 + 12 * (w429232 * (w048350 + 1) * x ^ 8 + 20 * w048350 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * w429232) +
      2 * ((w048350 + 1) * x ^ 8) / x ^ 2 ≤ 269 * w048350 ^ 3 * x := by
    rw [w823203]; linarith
  have c1 : x ≤ x ^ ((1 : ℝ) / 8) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 : ℝ) / 8 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have c2 : x ^ ((1 : ℝ) / 8) ≤ (θ + x) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have w915672 : w048350 ^ 3 ≤ w048350 ^ (10 ^ 6 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le w081952 (show (3 : ℝ) ≤ 10 ^ 6 by norm_num)
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have w550517 : 0 ≤ (θ + x) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have w383179 : 0 ≤ w048350 ^ 3 := by positivity
  have w548892 : 269 * w048350 ^ 3 ≤ 10 ^ 6 * w048350 ^ (10 ^ 6 : ℝ) := by linarith
  have w421463 : 269 * w048350 ^ 3 * x ≤ 269 * w048350 ^ 3 * (θ + x) ^ ((1 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left (c1.trans c2) (by positivity)
  have w858088 := mul_le_mul_of_nonneg_right w548892 w550517
  linarith

end w920300.v705012
