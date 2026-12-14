import P.M99484
import P.M89270
import P.M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open MeasureTheory Metric
set_option maxHeartbeats 1000000 in
theorem w731934 : w574838 := by
  intro w205450 w356157 w977709 n
  obtain ⟨c₀, hc₀, hN⟩ := w356157 n
  obtain ⟨c₁, hc₁, hC⟩ := w977709 n
  refine ⟨c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1, ?_⟩
  intro D w547519 t k f r hRA w654578 hf hk hr w700477 x hx y hy w005232
  have w050874 : ((c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1 : ℕ) : ℝ) = (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by push_cast; ring
  rw [w050874]
  have w793224 : y ∈ D.X := hy.1
  have w912682 : x ∈ D.X := hx.1
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w589149 : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have w163954 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  have h3 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
  have hnx : w225675 D k f x ≤ 1 := w700477 x hx
  have hny : w225675 D k f y ≤ 1 := w700477 y hy
  have w978878 : 0 ≤ w225675 D k f x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have w083915 : 0 ≤ w225675 D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  by_cases w619423 : 1 ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r
  · exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  push Not at w619423
  have w821773 : (1 : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
    have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    linarith
  have w839977 : (1 : ℝ) ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k := one_le_mul_of_one_le_of_one_le w821773 w578897
  have hr1 : r < 1 := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ (((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k) * r := mul_le_mul_of_nonneg_right w839977 hr
      _ < 1 := w619423
  have w166388 : (c₁ : ℝ) * k * r < 1 := by
    have w772902 : (c₁ : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
      have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
      have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
      linarith
    calc (c₁ : ℝ) * k * r ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w772902 w306636.le) hr
      _ < 1 := w619423
  have w227885 : r ^ 2 ≤ k * r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ ≤ k * r := mul_le_mul_of_nonneg_right w578897 hr
  have hrr1 : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ = r := one_mul r
  have hInv : v601406 D t y := ⟨hRA, w654578, hy.2, w793224⟩
  obtain ⟨d, -, -, β, χ, hch⟩ := hC D w547519 t y hInv
  have w877104 : v974390 D y x ≤ r ^ 2 := w005232.2
  have w260074 : 0 ≤ v974390 D y x := w602084 D w793224 _
  have hsym : v974390 D y x = v974390 D x y := ((w205450 D y w793224).2.2.1 x w912682).2.2.1
  have w018716 : (c₁ : ℝ) * v974390 D y x < 1 := by
    have e1 : (c₁ : ℝ) * v974390 D y x ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left w877104 (by positivity)
    have e2 := mul_le_mul_of_nonneg_left w227885 (by positivity : (0 : ℝ) ≤ c₁)
    linarith
  obtain ⟨a₀, ha₀, hxa⟩ := hch.w069986.2 x hx w018716
  have w549795 : χ 0 = y := hch.w069986.1
  have w572752 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) 1 := mem_ball_self one_pos
  have w660000 := hch.pt 0 w572752
  have w474357 := hch.pt a₀ ha₀
  have w368024 : ‖a₀‖ ^ 2 ≤ c₁ * v974390 D x y := by
    have := ((w474357.2.2) 0 w572752).1
    rwa [sub_zero, hxa, w549795] at this
  have w901742 : ‖a₀‖ ≤ c₁ * r := by
    have h2 : ‖a₀‖ ^ 2 ≤ ((c₁ : ℝ) * r) ^ 2 := by
      rw [← hsym] at w368024
      calc ‖a₀‖ ^ 2 ≤ c₁ * v974390 D y x := w368024
        _ ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left w877104 (by positivity)
        _ = 1 * (c₁ * r ^ 2) := (one_mul _).symm
        _ ≤ c₁ * (c₁ * r ^ 2) := mul_le_mul_of_nonneg_right w589149 (by positivity)
        _ = ((c₁ : ℝ) * r) ^ 2 := by ring
    calc ‖a₀‖ = √(‖a₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(((c₁ : ℝ) * r) ^ 2) := Real.sqrt_le_sqrt h2
      _ = c₁ * r := Real.sqrt_sq (by positivity)
  have w173942 : ∀ x' ∈ D.X, D.w825404 (w595371 D y) x' ≠ 0 := fun x' hx' => ((w205450 D y w793224).2.2.1 x' hx').2.1
  have hg : 0 < w964983.v376252 D y := by
    show 0 < ‖D.w825404 (w595371 D y) y‖
    exact norm_pos_iff.2 (w173942 y w793224)
  obtain ⟨φ, w366310, hφ⟩ := ((w205450 D y w793224).1 f).1 hf
  obtain ⟨ψ, w572745, hψ⟩ := ((w205450 D y w793224).1 (fun x' => D.w825404 (w595371 D y) x')).1 (w609422 D (w595371 D y))
  set s : ℂ := ((√(w964983.v376252 D y ^ k) : ℝ) : ℂ) with hs
  set F : (Fin d → ℂ) → ℂ := fun b => φ (β b) * ψ (β b) ^ k / s with w517647
  have w839783 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, F b = f (χ b) * D.w825404 (w595371 D y) (χ b) ^ k / s := by
    intro b hb
    have hpb := hch.pt b hb
    have w817308 : χ b ∈ D.X := hpb.1.1
    rw [w517647]
    simp only
    rw [← hpb.2.1, ← hφ _ w817308, ← hψ _ w817308]
  have hmaps : Set.MapsTo β (ball 0 1) (D.co y '' D.X) := fun b hb => ⟨χ b, (hch.pt b hb).1.1, (hch.pt b hb).2.1⟩
  have w995398 : DifferentiableOn ℂ F (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun b => φ (β b)) (ball 0 1) := w366310.comp β.differentiable.differentiableOn hmaps
    have h2 : DifferentiableOn ℂ (fun b => ψ (β b)) (ball 0 1) := w572745.comp β.differentiable.differentiableOn hmaps
    have h3 : DifferentiableOn ℂ (fun b => φ (β b) * ψ (β b) ^ k) (ball 0 1) := h1.mul (h2.pow k)
    rw [w517647]
    simp only [div_eq_mul_inv]
    exact h3.mul_const s⁻¹
  have w481011 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, w225675 D k f (χ b) = ‖F b‖ * √(w687699 D (χ b) y ^ k) := by
    intro b hb
    rw [w839783 b hb]
    exact w938658 D k f (χ b) y (w173942 _ (hch.pt b hb).1.1) hg
  have w215903 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one w306636]; exact w578897
  have w532320 : (0 : ℝ) < 1 / k := by positivity
  have w172889 : ∀ b ∈ ball (0 : Fin d → ℂ) (1 / k), ‖F b‖ ≤ 3 ^ c₀ := by
    intro b hb
    have hb1 : b ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball w215903 hb
    have hpb := hch.pt b hb1
    have w817308 : χ b ∈ D.X := hpb.1.1
    have hnb : w225675 D k f (χ b) ≤ 1 := w700477 _ hpb.1
    have w872332 : ‖b‖ < 1 / k := by rwa [mem_ball, dist_zero_right] at hb
    have w761284 : v974390 D y (χ b) ≤ 1 / k := by
      have h := (w660000.2.2 b hb1).2
      rw [w549795, zero_sub, norm_neg] at h
      have w489760 : ‖b‖ ≤ 1 := le_trans w872332.le w215903
      calc v974390 D y (χ b) ≤ ‖b‖ ^ 2 := h
        _ = ‖b‖ * ‖b‖ := sq _
        _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left w489760 (norm_nonneg _)
        _ = ‖b‖ := mul_one _
        _ ≤ 1 / k := w872332.le
    have w103048 : 0 ≤ v974390 D y (χ b) := w602084 D w793224 _
    obtain ⟨w401770, -, w337119, -⟩ := hN D w547519 (χ b) w817308 y w793224
    have hk' : 1 ≤ w687699 D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (w687699 D (χ b) y * (1 + v974390 D y (χ b)) ^ c₀) ^ k := one_le_pow₀ w337119
        _ = w687699 D (χ b) y ^ k * (1 + v974390 D y (χ b)) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ w687699 D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by gcongr
    have hE := w767869 c₀ k hk
    rw [w481011 b hb1] at hnb
    have w173979 : 0 < w687699 D (χ b) y ^ k := pow_pos w401770 k
    have hsq : ‖F b‖ ^ 2 * w687699 D (χ b) y ^ k ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (by positivity) hnb
      rwa [mul_pow, Real.sq_sqrt w173979.le] at h
    have w966046 : (0 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hk' (sq_nonneg ‖F b‖)
    have e2 := mul_le_mul_of_nonneg_right hsq w966046
    have w572075 : (3 : ℝ) ^ c₀ ≤ (3 ^ c₀ : ℝ) ^ 2 := le_self_pow₀ h3 two_ne_zero
    have w392273 : ‖F b‖ ^ 2 ≤ (3 ^ c₀ : ℝ) ^ 2 := by linarith
    calc ‖F b‖ = √(‖F b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((3 ^ c₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt w392273
      _ = 3 ^ c₀ := Real.sqrt_sq (by positivity)
  have w646709 : DifferentiableOn ℂ F (ball 0 (1 / k)) := w995398.mono (ball_subset_ball w215903)
  have w428092 : Set.MapsTo F (ball 0 (1 / k)) (closedBall (F 0) (2 * 3 ^ c₀)) := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) (1 / k) := mem_ball_self w532320
    calc ‖F b - F 0‖ ≤ ‖F b‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 3 ^ c₀ + 3 ^ c₀ := add_le_add (w172889 b hb) (w172889 0 h0)
      _ = 2 * 3 ^ c₀ := by ring
  have w424260 : a₀ ∈ ball (0 : Fin d → ℂ) (1 / k) := by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ w306636]
    calc ‖a₀‖ * k ≤ c₁ * r * k := mul_le_mul_of_nonneg_right w901742 w306636.le
      _ = c₁ * k * r := by ring
      _ < 1 := w166388
  have w877843 := dist_le_div_mul_dist_of_mapsTo_ball w646709 w428092 w424260
  rw [dist_zero_right, dist_eq_norm, div_div_eq_mul_div, div_one] at w877843
  have hxv : w225675 D k f x = ‖F a₀‖ * √(w687699 D x y ^ k) := by rw [← hxa]; exact w481011 a₀ ha₀
  have w947008 : w687699 D y y = 1 := by
    show w964983.v376252 D y * w964983.v376252 D y / ‖D.w825404 (w595371 D y) y‖ ^ 2 = 1
    have e : w964983.v376252 D y = ‖D.w825404 (w595371 D y) y‖ := rfl
    rw [← e]; field_simp
  have hyv : w225675 D k f y = ‖F 0‖ := by
    rw [← w549795, w481011 0 w572752, w549795, w947008, one_pow, Real.sqrt_one, mul_one]
  obtain ⟨w401770, w653026, w337119, -⟩ := hN D w547519 x w912682 y w793224
  have w887411 : w687699 D x y ≤ 1 := by
    have : 0 ≤ v974390 D y x / c₀ := div_nonneg w260074 (Nat.cast_nonneg _)
    calc w687699 D x y = w687699 D x y * 1 := (mul_one _).symm
      _ ≤ w687699 D x y * (1 + v974390 D y x / c₀) := mul_le_mul_of_nonneg_left (by linarith) w401770.le
      _ ≤ 1 := w653026
  set P := √(w687699 D x y ^ k) with hP
  have hu0 : 0 ≤ w687699 D x y ^ k := pow_nonneg w401770.le k
  have hu1 : w687699 D x y ^ k ≤ 1 := pow_le_one₀ w401770.le w887411
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP1 : P ≤ 1 := Real.sqrt_le_one.2 hu1
  have w577635 : w687699 D x y ^ k ≤ P := by
    have := Real.mul_self_sqrt hu0
    rw [← hP] at this
    calc w687699 D x y ^ k = P * P := this.symm
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left hP1 hP0
      _ = P := mul_one P
  have w800715 : 1 / (1 + v974390 D y x) ^ (c₀ * k) ≤ w687699 D x y ^ k := by
    have h1 : (1 : ℝ) ≤ w687699 D x y ^ k * (1 + v974390 D y x) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (w687699 D x y * (1 + v974390 D y x) ^ c₀) ^ k := one_le_pow₀ w337119
        _ = w687699 D x y ^ k * (1 + v974390 D y x) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
    rw [div_le_iff₀ (by positivity)]
    exact h1
  have w581103 := w918707 (c₀ * k) w260074
  push_cast at w581103
  have h1P : 1 - P ≤ c₀ * k * r := by
    have : (c₀ : ℝ) * k * v974390 D y x ≤ c₀ * k * r := by
      have : v974390 D y x ≤ r := le_trans w877104 hrr1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hF0 : ‖F 0‖ ≤ 1 := by rw [← hyv]; exact hny
  have w432112 : 0 ≤ ‖F 0‖ := norm_nonneg _
  have hw := abs_norm_sub_norm_le (F a₀) (F 0)
  rw [abs_le] at hw
  rw [hxv, hyv]
  have hw0 : 0 ≤ ‖F a₀ - F 0‖ := norm_nonneg _
  have hfin : ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * c₁ * k * r := by
    calc ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * k * ‖a₀‖ := w877843
      _ ≤ 2 * 3 ^ c₀ * k * (c₁ * r) := by gcongr
      _ = 2 * 3 ^ c₀ * c₁ * k * r := by ring
  have w370123 : 0 ≤ (k : ℝ) * r := by positivity
  rw [abs_le]
  have w786827 : (0 : ℝ) ≤ c₁ * (k * r) := mul_nonneg (Nat.cast_nonneg _) w370123
  have w483838 : (0 : ℝ) ≤ c₀ * (k * r) := mul_nonneg (Nat.cast_nonneg _) w370123
  constructor
  · linarith [w786827, w483838, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ‖F 0‖) (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ + (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg w432112 (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
  · linarith [w786827, w483838, mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ - (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg w432112 (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
end w581521.w926680
