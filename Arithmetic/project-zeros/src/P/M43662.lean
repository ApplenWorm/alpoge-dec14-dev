module
public import P.M03453
public import P.M51577

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w354834 (sc : w816080) (k : ℕ) : 0 ≤ w648824.v670591 sc k := by
  unfold w648824.v670591
  exact Real.rpow_nonneg (by linarith [sc.w487912]) _

theorem w953316 (sc : w816080) : w648824.v670591 sc 1 ≤ w648824.v670591 sc 5 := by
  unfold w648824.v670591
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.w487912]) (by norm_num)

theorem w830377 (sc : w816080) : sc.T ^ (1 / 2000 : ℝ) * w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  unfold w648824.v670591
  rw [← Real.rpow_add w404670, ← Real.rpow_mul_natCast w404670.le]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem w413609 {sc : w816080} (w890153 : w648824.w841544 sc) {τ hh : ℝ} (w551961 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-2 : ℝ))
    (w767044 : 0 ≤ hh) (w646872 : hh ≤ sc.T) : w001460 τ hh ≤ w648824.v670591 sc 5 := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have w351974 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = sc.T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul w404670.le]; norm_num
  have h2 : τ * hh ≤ sc.T ^ (-2 : ℝ) * sc.T := mul_le_mul hτ w646872 w767044 (by positivity)
  have h3 : sc.T ^ (-2 : ℝ) * sc.T = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one w404670.ne']; norm_num
  have h4 : sc.T ^ (-(3 : ℝ) / 2) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have w306891 : (4 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) w351974 (by norm_num)
    have e : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5 : 4 * sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(1 : ℝ) / 2) := by
    have e : sc.T ^ (-(1 : ℝ) / 2) = sc.T ^ (1 / 2 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [← Real.rpow_add w404670]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right w306891 (by positivity)
  have w911673 : sc.T ^ (-(1 : ℝ) / 2) ≤ w648824.v670591 sc 5 ^ 2 := by
    unfold w648824.v670591
    rw [← Real.rpow_mul_natCast w404670.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h7 : 3 * τ ^ ((3 : ℝ) / 4) + τ * hh ≤ w648824.v670591 sc 5 ^ 2 := by linarith
  unfold w001460
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * hh) ≤ Real.sqrt (w648824.v670591 sc 5 ^ 2) := Real.sqrt_le_sqrt h7
    _ = w648824.v670591 sc 5 := Real.sqrt_sq (w354834 sc 5)

theorem w483082 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 2000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 2000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h2 : Θ ^ (2000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have w423507 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul w423507]; norm_num
      _ ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

theorem w410547 {c : ℕ} (hc : 2000 ≤ c) {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} (hN : v037641 h η β r k₀)
    (hR : w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0) :
    (w288658 β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one w857782
  have hr : (2 * r : ℝ) ≤ w021946 β r := by
    have hβ := hN.w751549
    have hβ' := hN.w496059
    have w264636 : 60 * (r : ℝ) / β ≤ w021946 β r := Nat.le_ceil _
    have : 2 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; nlinarith
    linarith
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have hΘ : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := w483082 w857782 hc hR.env.w412723
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have e : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) = (10 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have w754179 : (2 : ℝ) ≤ (10 : ℝ) ^ (5 / 2 : ℝ) :=
      le_trans (by norm_num) (Real.self_le_rpow_of_one_le (by norm_num) (by norm_num))
    linarith
  clear hT
  have e : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  have w076686 := hR.w776342
  have w846707 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
  rw [hρ, e]
  nlinarith

theorem w986281 {x w450218 T M : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : x ^ 2 ≤ w450218 * T ^ (1 / 1000 : ℝ) * M) :
    x ≤ Real.sqrt |w450218| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
  have e : Real.sqrt (T ^ (1 / 1000 : ℝ)) = T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]; norm_num
  have h' : x ^ 2 ≤ |w450218| * T ^ (1 / 1000 : ℝ) * M :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hM)
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (|w450218| * T ^ (1 / 1000 : ℝ) * M) := Real.sqrt_le_sqrt h'
    _ = Real.sqrt |w450218| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _), e]

theorem w785592 {A P S w924442 δ ε t w574061 w727708 M w450218 w176785 w240050 : ℝ}
    (hcone : A ^ 2 - A * δ - P * ε ≤ w924442) (hS : S ^ 2 ≤ A ^ 2 + w240050 * w727708 ^ 2 * M)
    (w671926 : 0 ≤ A) (hA : A ≤ Real.sqrt |w450218| * t * Real.sqrt M) (hP0 : 0 ≤ P)
    (hP : P ≤ 3 * (Real.sqrt |w450218| * t * Real.sqrt M)) (w522544 : 0 ≤ δ) (hδ : δ ≤ 2 * w574061 * Real.sqrt M + 12 * w574061)
    (hε0 : 0 ≤ ε) (hε : ε ≤ |w176785| * w574061 * Real.sqrt M) (w846707 : 0 ≤ t) (w337467 : 0 ≤ w574061) (hte : t * w574061 ≤ w727708 ^ 2)
    (w646646 : 0 ≤ M) (hMs : Real.sqrt M ≤ M) :
    S ^ 2 - (|w240050| + 14 * Real.sqrt |w450218| + 3 * Real.sqrt |w450218| * |w176785|) * w727708 ^ 2 * M ≤ w924442 := by
  set q := Real.sqrt |w450218| with hq
  set m := Real.sqrt M with hm
  have w190203 : 0 ≤ q := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = M := Real.mul_self_sqrt w646646
  have w582487 : A * δ ≤ 14 * q * w727708 ^ 2 * M := by
    have s1 : A * δ ≤ (q * t * m) * (2 * w574061 * m + 12 * w574061) :=
      mul_le_mul hA hδ w522544 (by positivity)
    have s2 : (q * t * m) * (2 * w574061 * m + 12 * w574061) = q * (t * w574061) * (2 * (m * m) + 12 * m) := by ring
    have w624511 : 2 * (m * m) + 12 * m ≤ 14 * M := by rw [hmm]; linarith
    have w886459 : q * (t * w574061) * (2 * (m * m) + 12 * m) ≤ q * (t * w574061) * (14 * M) :=
      mul_le_mul_of_nonneg_left w624511 (by positivity)
    have w407511 : q * (t * w574061) * (14 * M) ≤ q * w727708 ^ 2 * (14 * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte w190203) (by positivity)
    nlinarith
  have hPε : P * ε ≤ 3 * q * |w176785| * w727708 ^ 2 * M := by
    have s1 : P * ε ≤ (3 * (q * t * m)) * (|w176785| * w574061 * m) := mul_le_mul hP hε hε0 (by positivity)
    have s2 : (3 * (q * t * m)) * (|w176785| * w574061 * m) = 3 * q * |w176785| * (t * w574061) * (m * m) := by ring
    have w624511 : 3 * q * |w176785| * (t * w574061) * (m * m) ≤ 3 * q * |w176785| * w727708 ^ 2 * (m * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte (by positivity)) (by positivity)
    rw [hmm] at s2 w624511
    linarith
  have w226095 : w240050 * w727708 ^ 2 * M ≤ |w240050| * w727708 ^ 2 * M := by
    have : 0 ≤ w727708 ^ 2 * M := by positivity
    nlinarith [le_abs_self w240050]
  nlinarith

end w920300.v468098.w990366.w027765
