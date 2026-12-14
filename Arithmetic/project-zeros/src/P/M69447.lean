module

public import P.M40442
public import P.M34049
public import P.M64312
public import P.M46911
public import P.M51302
public import P.M94734

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w539263

open w883580 w357961 w357961.w080701 w903466

set_option maxHeartbeats 800000 in
theorem w218620 (w : w883580.w178017) (s : w816080) {a : ℕ → ℝ → ℝ≥0} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q]
    (hG : s.T ^ 20 ≤ s.G) (he : s.e ≤ (s.T ^ 2)⁻¹) (w463900 : Real.log Q₀ ≤ s.T / 2)
    (J₀ : w.w514595 s Q₀ a) (B₀ : w131897 → ZMod Q₀) (X : w131897 → ZMod q) (hBX : w369767 (v908891 B₀ X)) :
    w.v090508 (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨hB, hX, hi⟩ := w250976.1 hBX
  have hV : w369767 (v156606 B₀ (w136914 X)) :=
    (Indep.w381272 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  set T := s.T with w954161
  set G := s.G with w281082
  have hT : 100 ≤ T := s.w487912
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w787238 : T ^ 20 = T ^ 17 * T ^ 3 := by ring
  have w221341 : 100 ^ 17 ≤ T ^ 17 := pow_le_pow_left₀ (by norm_num) hT 17
  have w743664 : T ≤ G := le_trans (le_self_pow₀ w857782 (by norm_num)) hG
  have w736210 : 0 < G := by linarith
  have w417284 : 1 ≤ G := by linarith
  have w242684 : 10 ^ 30 * T ^ 3 ≤ G := by
    have h1 : (10 : ℝ) ^ 30 ≤ 100 ^ 17 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right (h1.trans w221341) (show (0 : ℝ) ≤ T ^ 3 by positivity)
    linarith only [h2, w787238, hG]
  have w473959 : (10 : ℝ) ^ 36 ≤ G := by
    have h1 : (100 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 30 by norm_num)
    have h3 : (10 : ℝ) ^ 30 * 100 ^ 3 = 10 ^ 36 := by norm_num
    linarith only [h2, h3, w242684]
  obtain ⟨y₀, hy₀, w287132⟩ := J₀.approx _ hV
  have w252779 : H B₀ ≤ T ^ 2 := by
    rw [w369767.H hB, ZMod.card]
    have h := mul_le_mul_of_nonneg_right w857782 w404670.le
    have e : T ^ 2 = T * T := by ring
    linarith only [w463900, h, e, w404670]
  have w522544 : (0 : ℝ) < 1 / (10 * T) := by positivity
  have hδ1 : 1 / (10 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨s₀, hs₀, w881913, -⟩ := w254753 w.w727006 hB.1 (σ := T) (δ := 1 / (10 * T)) w857782 w522544 hδ1 w252779
  have hxw : (10 : ℝ) ^ 6 ≤ (G ^ 8) ^ 140 := by
    have h1 : (1 : ℝ) ≤ G ^ 8 := one_le_pow₀ w417284
    calc (10 : ℝ) ^ 6 ≤ G := by linarith only [w473959]
      _ ≤ G ^ 8 := le_self_pow₀ w417284 (by norm_num)
      _ ≤ (G ^ 8) ^ 140 := le_self_pow₀ h1 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := w127349 hxw
  have w154330 : Real.log (T / (1 / (10 * T))) ≤ 10 * T ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T / (1 / (10 * T)) by positivity)
    have e : T / (1 / (10 * T)) = 10 * T ^ 2 := by field_simp
    rw [e] at h ⊢
    linarith
  have w565757 : 0 ≤ Real.log (T / (1 / (10 * T))) := by
    apply Real.log_nonneg
    rw [show T / (1 / (10 * T)) = 10 * T ^ 2 by field_simp]
    nlinarith
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, R = 20 * T * (1 + Real.log (T / (1 / (10 * T)))) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 2000 * (T + 1) := ⟨_, rfl⟩
  rw [← hR₁, ← hB₁] at hs₀
  have w694410 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have w755758 : R₁ ≤ G := by
    have h1 : R₁ ≤ 20 * T * (1 + 10 * T ^ 2) := by
      rw [hR₁]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w828013 : T ≤ T ^ 3 := le_self_pow₀ w857782 (by norm_num)
    have e : 20 * T * (1 + 10 * T ^ 2) = 20 * T + 200 * T ^ 3 := by ring
    have h2 : 20 * T * (1 + 10 * T ^ 2) ≤ 10 ^ 30 * T ^ 3 := by
      rw [e]; linarith only [w828013, pow_pos w404670 3]
    linarith only [h1, h2, w242684]
  have w789661 : B₁ ≤ G := by
    have w828013 : T ≤ T ^ 3 := le_self_pow₀ w857782 (by norm_num)
    have : 2000 * (T + 1) ≤ 10 ^ 30 * T ^ 3 := by linarith only [w828013, w857782]
    rw [hB₁]; linarith only [this, w242684]
  have w688451 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w633919 : 10 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ G by linarith only [w473959]) w736210.le
    have e : G * G = G ^ 2 := by ring
    linarith only [h, e]
  have hS2 : (100 : ℝ) ≤ G ^ 2 := by linarith only [w633919, w473959]
  have w140131 : 1 / G ^ 2 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [w633919, w743664])
  have w099661 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    refine le_trans ?_ hΛ
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ w417284 (by norm_num)
  obtain ⟨w₁, hw₁, w433202, -⟩ := w429240 w.w727006 ω hS2 w140131 hδ1 w688451 (w755758.trans w688451) w688451
    (w789661.trans w688451) w099661 hy₀ hs₀
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, R = G + R₁ + 1 / (10 * T) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = G + B₁ + 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) := ⟨_, rfl⟩
  rw [← hR₂, ← hB₂] at hw₁
  have w903400 : 1 / (10 * T) ≤ 1 := hδ1
  have w817782 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos w736210]
  have w870257 : 0 ≤ Real.log G := Real.log_nonneg w417284
  have w319637 : G ≤ R₂ := by rw [hR₂]; linarith
  have w209523 : R₂ ≤ 3 * G := by rw [hR₂]; linarith
  have w337155 : B₂ ≤ G ^ 3 := by
    have hl : Real.log (G ^ 2) ≤ 2 * G := by rw [Real.log_pow]; push_cast; linarith
    have w308160 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
    have h1 : 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) ≤ 10 ^ 4 * (3 * G) * (2 * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hl w308160 (by positivity)
    have h2 : (10 : ℝ) ^ 36 * G ^ 2 ≤ G ^ 3 := by
      have : G ^ 3 = G * G ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right w473959 (by positivity)
    have h3 : 2 * G + 6 * 10 ^ 4 * G ^ 2 ≤ 10 ^ 36 * G ^ 2 := by
      linarith only [w633919, pow_pos w736210 2]
    have e : 10 ^ 4 * (3 * G) * (2 * G) = 6 * 10 ^ 4 * G ^ 2 := by ring
    rw [hB₂]; linarith only [h1, h2, h3, e, w789661]
  have w244132 : 0 < R₂ := by linarith
  have w646646 : (0 : ℝ) < (40 * R₂ * T) ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(40 * R₂ * T) ^ 2⌉₊ := ⟨_, rfl⟩
  have w128625 : 0 < N := by rw [hN]; exact Nat.ceil_pos.2 w646646
  have w534638 : (40 * R₂ * T) ^ 2 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have w878128 : (N : ℝ) ≤ 14401 * G ^ 4 := by
    have h1 : (N : ℝ) < (40 * R₂ * T) ^ 2 + 1 := by rw [hN]; exact Nat.ceil_lt_add_one w646646.le
    have w536068 : 40 * R₂ * T ≤ 40 * (3 * G) * G :=
      mul_le_mul (mul_le_mul_of_nonneg_left w209523 (by norm_num)) w743664 w404670.le (by positivity)
    have h2b : 40 * (3 * G) * G = 120 * G ^ 2 := by ring
    have h3 : (40 * R₂ * T) ^ 2 ≤ (120 * G ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (w536068.trans h2b.le) 2
    have w233372 : (120 * G ^ 2) ^ 2 = 14400 * G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ w417284
    linarith
  have w093538 : G ^ 4 * G ^ 4 = G ^ 8 := by ring
  have w452330 : (10 : ℝ) ^ 36 ≤ G ^ 4 := w473959.trans (le_self_pow₀ w417284 (by norm_num))
  have w160884 : G ≤ G ^ 8 := le_self_pow₀ w417284 (by norm_num)
  have w759825 : G ^ 2 ≤ G ^ 8 := pow_le_pow_right₀ w417284 (by norm_num)
  have w496678 : (100 : ℝ) ≤ G ^ 8 := by linarith only [w160884, w473959]
  have w939494 : 1 / G ^ 8 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [w633919, w759825, w743664])
  have w568430 : R₂ ≤ G ^ 8 := by linarith only [w209523, w633919, w759825, w736210]
  have w514438 : B₂ ≤ G ^ 8 := by
    have : G ^ 3 ≤ G ^ 8 := pow_le_pow_right₀ w417284 (by norm_num)
    linarith
  have w790653 : (N : ℝ) ≤ G ^ 8 := by
    have h := mul_le_mul_of_nonneg_right (show (14401 : ℝ) ≤ G ^ 4 by linarith only [w452330])
      (show (0 : ℝ) ≤ G ^ 4 by positivity)
    linarith only [h, w093538, w878128]
  obtain ⟨w₂, hw₂, w185769, -⟩ := w917266 w.w727006 ω w496678 w939494 hδ1 w568430 w514438 hX.1 hw₁ w128625 w790653
    (σ := 1) one_pos le_rfl hΛ
  refine ⟨w₂, hw₂.mono ?_ ?_, ?_⟩
  · have h1 : G ^ 2 ≤ G ^ 10 := pow_le_pow_right₀ w417284 (by norm_num)
    linarith only [h1, w633919, w417284, w209523, w903400]
  · have w754594 : Real.log (G ^ 8) ≤ 8 * G := by rw [Real.log_pow]; push_cast; linarith
    have w797900 : 0 ≤ Real.log (G ^ 8) := by rw [Real.log_pow]; positivity
    have hR1 : R₂ + 1 ≤ 4 * G := by linarith
    have w728137 : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1) * Real.log (G ^ 8) ≤
        4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G)     * (8 * G) := by
      have h0 : (0 : ℝ) ≤ 4 * 10 ^ 5 * (N : ℝ)     := by positivity
      have hA : 4 * 10 ^ 5 * (N : ℝ) ≤ 4 * 10 ^    5 * (14401 * G ^ 4) := by linarith
      have hB : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1)    ≤ 4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) :=
        mul_le_mul hA hR1 (by linarith) (by positivity)
      exact mul_le_mul hB w754594 w797900 (by positivity)
    have w816346 : (4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) * (8 * G) : ℝ) = 184332800000 * G ^ 6 := by ring
    have w754179 : 10 ^ 12 * G ^ 6 ≤ G ^ 10 := by
      have e : G ^ 10 = G ^ 4 * G ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans   (by norm_num) w452330) (by positivity)
    have w859713 : G ^ 3 ≤ G ^ 6 := pow_le_pow_right₀ w417284 (by norm_num)
    have w911673 : (1 : ℝ) ≤ G ^ 6 := one_le_pow₀ w417284
    linarith only [w728137, w816346, w754179, w859713, w337155, w911673]
  ·
    have hsq : 40 * R₂ * T ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (show 0 ≤ 40 * R₂ * T by positivity)]
      exact Real.sqrt_le_sqrt w534638
    have hq : 2 * R₂ / Real.sqrt N ≤ 1 / (20 * T) := by
      have hpos : 0 < 40 * R₂ * T := by positivity
      calc 2 * R₂ / Real.sqrt N ≤ 2 * R₂ / (40 * R₂ * T) :=
            div_le_div_of_nonneg_left (by positivity) hpos hsq
        _ = 1 / (20 * T) := by
            have : R₂ ≠ 0 := by positivity
            field_simp; ring
    have d2 : dist (w831599 X w₁) (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) ≤
        dist w₁ (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀) := v155653.w646289 X _ _
    have d3 := dist_triangle w₁ (y₀ ⊞₂ s₀) (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)
    have w485701 := w903466.w933315 y₀ s₀ (J₀.Y (v156606 B₀ (w136914 X))) (w851296 w.A.tow058570 B₀)
    have w531433 := dist_triangle w₂ (w831599 X w₁) (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀))
    have w681963 : s.e ≤ 1 / (100 * T) := by
      refine he.trans ?_
      rw [one_div]
      have h := mul_le_mul_of_nonneg_right hT w404670.le
      have e : T ^ 2 = T * T := by ring
      exact inv_anti₀ (by positivity) (by linarith only [h, e])
    have hsum : 1 / (10 * T) + 1 / (20 * T) + (1 / (10 * T) + (1 / (100 * T) + 1 / (10 * T))) ≤ 1 / T := by
      have key : ∀ k : ℝ, 0 < k → 1 / (k * T) = (1 / T) / k := fun k hk => by field_simp
      rw [key 10 (by norm_num), key 20 (by norm_num), key 100 (by norm_num)]
      have ht := one_div_pos.2 w404670
      linarith only [ht]
    linarith only [w185769, hq, d2, d3, w485701, w531433, w433202, w287132, w881913, w681963, hsum]

end w920300.w539263
