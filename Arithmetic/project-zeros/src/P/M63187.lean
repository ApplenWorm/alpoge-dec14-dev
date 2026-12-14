module

public import P.M70871
public import P.M43166
public import P.M52681
public import P.M74048
public import P.M51302
public import P.M25131
public import P.M42796
public import P.M88502
public import P.M14995
public import P.M88747
public import P.M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w383813 {w : w178017 L} (g : w328301) (y : w.W.M.F) : w225675 (g • y) = w225675 y := by
  have h := w446982 g y y
  rw [w206583, w206583] at h
  exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 h

theorem w074037 {c w435135 S X M : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ S) (w262360 : 0 ≤ w435135) (hL : w435135 ≤ 2 * S)
    (hX : X + 1 ≤ M) (hM : 0 ≤ M) : 10 * c * (X + 1) * w435135 ≤ 20 * S ^ 2 * M := by
  have h0 : 0 ≤ c * w435135 := mul_nonneg hc0 w262360
  have h1 : c * w435135 ≤ S * (2 * S) := mul_le_mul hc hL w262360 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h1 hM]

theorem w721838 {S : ℝ} (hS1 : 1 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ∧ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ≤ 320 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have w962639 : S / S⁻¹ ^ 14 = S ^ 15 := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rw [w962639, Real.log_pow]
  have h0 := Real.log_nonneg hS1
  have h1 := Real.log_le_sub_one_of_pos hS0
  push_cast
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h1 hS0.le]

set_option maxHeartbeats 800000 in
theorem w245795 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : w728443 w ω y x e δ) (w760178 : w036615) (w421561 : w225675 (w760178.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (w041845 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      w728443 w ω y' (fun P => w920300.v493898.v815277 (w.A.res P) w760178 ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  obtain ⟨⟨hS, w903318, w817782, hΛ⟩, hω, w916902⟩ := hreg
  have w877290 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have w596815 : w.w809109 ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans w916902
  have w913415 : (10 : ℝ) ^ 20 ≤ S := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.w809109 ^ 10 := pow_le_pow_left₀ (by norm_num) w877290 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w628739 : 0 ≤ w.w809109 := by linarith
  have w729198 : (0 : ℝ) ≤ ϱ := ϱ.2
  have w417284 : 1 ≤ G := (one_le_pow₀ hS1).trans w903318
  have w578794 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have w055827 : 1 ≤ S ^ 7 := one_le_pow₀ hS1
  have w311548 : 20000 * S ^ 9 ≤ G := by
    have h1 : S ^ 50 = S ^ 9 * S ^ 41 := by ring
    have h2 : 20000 ≤ S ^ 41 := (by linarith : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have h3 : 0 ≤ S ^ 9 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have w024144 : S ^ 7 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have w745053 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have w168613 : Real.log (2 * G) ≤ 2 * S := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have w819071 : 0 ≤ Real.log (2 * G) := Real.log_nonneg (by linarith)
  have htop : w225675 (w760178.top w.W) ≤ S := (pow_le_pow_iff_left₀ (w603083 _) hS0.le two_ne_zero).1 w421561
  have w707145 : w225675 (w851296 w.W (w886509 w760178.I)) ≤ S := by
    rw [w036615.v385934 (W := w.W) w760178, w383813] at htop
    exact htop
  have w779092 : w225675 (w457746 w.W w760178.I) ≤ S := by
    rw [(w098175 (w616543 (W := w.W) w760178.I)).1]
    exact w707145
  have hu : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 ≤ S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have w265392 : S⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have w535692 : 0 < S⁻¹ ^ 14 := by positivity
  have w797849 : S⁻¹ ^ 14 ≤ 1 := pow_le_one₀ hu0 hu1
  have w181242 : S * S⁻¹ ^ 14 = S⁻¹ ^ 13 := by
    calc S * S⁻¹ ^ 14 = S⁻¹ ^ 13 * (S * S⁻¹) := by ring
      _ = S⁻¹ ^ 13 := by rw [hu, mul_one]
  have w567961 : S⁻¹ ^ 13 ≤ 1 := pow_le_one₀ hu0 hu1
  have w343674 : 1 / (2 * G) ≤ S⁻¹ ^ 13 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : S ^ 13 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have w361062 : 4 * S⁻¹ ^ 13 ≤ S⁻¹ ^ 12 := by
    have : S⁻¹ ^ 13 = S⁻¹ ^ 12 * S⁻¹ := pow_succ _ _
    rw [this]
    have := mul_le_mul_of_nonneg_left w265392 (pow_nonneg hu0 12)
    linarith
  obtain ⟨w708019, w467552⟩ := w721838 hS1
  have w022964 : (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) ≤ 320 * S ^ 3 := by
    have := mul_le_mul w041845 w467552 w708019 hS0.le
    have e : S * (320 * S ^ 2) = 320 * S ^ 3 := by ring
    linarith
  have w484777 : 0 ≤ (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) := mul_nonneg w729198 w708019
  have w790301 : w.w809109 * (S + 1) ≤ 2 * S ^ 2 := by
    have := mul_le_mul w596815 (by linarith : S + 1 ≤ 2 * S) (by linarith) hS0.le
    have e : S * (2 * S) = 2 * S ^ 2 := by ring
    linarith
  have w461817 : (ϱ : ℝ) * (w.w809109 * (S + 1)) ≤ 2 * S ^ 3 := by
    have := mul_le_mul w041845 w790301 (by positivity) hS0.le
    have e : S * (2 * S ^ 2) = 2 * S ^ 3 := by ring
    linarith
  have w307846 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans w903318
  have w313499 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
  have w224482 : 1000 * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 3)
    have e : S * S ^ 3 = S ^ 4 := by ring
    linarith
  obtain ⟨t0, w701482, -, w386067⟩ := w883580.Field.v690086.w525120 w (w437213 (w063112.w977788 w760178.I)) hS1 w535692 w797849 w707145
  obtain ⟨n0, w528312, -, w406909⟩ := w883580.Field.v690086.w970986 w w760178.I hS1 w535692 w797849 w779092
  have ht := (w178017.IsRat.g w w701482 w760178.g).smul ϱ
  have hn := (w178017.IsRat.g w w528312 w760178.g).smul ϱ
  have w936746 : w.w809109 ≤ 2 * G := by linarith
  have w099661 : (2 * G) ^ 10 ≤ ω.Λ := by
    have h1 : 2 * G ≤ G ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by linarith : (0 : ℝ) ≤ G)
      rw [pow_two]; exact this
    have h2 : (2 * G) ^ 10 ≤ (G ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    have h3 : (G ^ 2) ^ 10 ≤ G ^ 1000 := by rw [← pow_mul]; exact pow_le_pow_right₀ w417284 (by norm_num)
    linarith
  have w715732 : (100 : ℝ) ≤ 2 * G := by linarith
  obtain ⟨v1, w601272, -, w158569⟩ := w883580.Field.v690086.w429240 w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) w715732 w936746 w343674 w567961
    (by linarith) (by linarith) (by linarith) (by linarith) w099661 hy ht
  have hX1 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 322 * S ^ 7 := by linarith
  have w119855 := w074037 w628739 w596815 w819071 w168613 hX1 (by positivity)
  have e1 : 20 * S ^ 2 * (322 * S ^ 7) = 6440 * S ^ 9 := by ring
  obtain ⟨v2, w047539, -, w319158⟩ := w883580.Field.v690086.w429240 w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) w715732 w936746 w343674 w567961
    (by linarith) (by linarith) (by linarith) (by linarith) w099661 w601272 hn
  have hX2 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + S⁻¹ ^ 13 +
      (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 643 * S ^ 7 := by linarith
  have w775326 := w074037 w628739 w596815 w819071 w168613 hX2 (by positivity)
  have e2 : 20 * S ^ 2 * (643 * S ^ 7) = 12860 * S ^ 9 := by ring
  refine ⟨v2, w047539.mono ?_ ?_, ?_⟩
  · linarith
  · have w687945 : S ^ 30 = S ^ 9 * S ^ 21 := by ring
    have h21 : 20000 ≤ S ^ 21 := (by linarith     : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have := mul_le_mul_of_nonneg_left h21 (by     positivity : (0 : ℝ) ≤ S ^ 9)
    linarith
  · obtain ⟨g, hg0, w112245, hm⟩ := h
    refine ⟨g, hg0, w112245, ?_⟩
    have w264725 := v052466.w953472.v873474 ω hm (v052466.w953472.v873474 ω w158569 w319158)
    refine v052466.w953472.mono ω w264725 (by have := pow_nonneg hu0 13; linarith) fun P hP hQ => ?_
    obtain ⟨w307765, ⟨w146387, -⟩, ⟨w376242, -⟩⟩ := hQ
    have hPs : P ∈ w.w467740 := hω (Finset.mem_coe.2 hP)
    have w098450 : w.v040221 P (ϱ • (w760178.g • t0)) = ϱ • (w760178.g • w.v040221 P t0) := by
      rw [w.w048352 P ϱ, w.w437036 hPs w760178.g t0]
    have hrn : w.v040221 P (ϱ • (w760178.g • n0)) = ϱ • (w760178.g • w.v040221 P n0) := by
      rw [w.w048352 P ϱ, w.w437036 hPs w760178.g n0]
    have dt : dist (w.v040221 P (ϱ • (w760178.g • t0))) (ϱ • w760178.top (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [w098450, w036615.v385934 (W := w.A.res P) w760178, w903466.v039638, _root_.dist_smul]
      have := mul_le_mul w041845 (show dist (w.v040221 P t0) (w851296 (w.A.res P) (w886509 w760178.I)) ≤ S⁻¹ ^ 14 from w386067 P hPs)
        dist_nonneg hS0.le
      linarith
    have w807418 : dist (w.v040221 P (ϱ • (w760178.g • n0))) (ϱ • w760178.v480196 (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hrn, w036615.v480196, w903466.v039638, _root_.dist_smul]
      have := mul_le_mul w041845 (w406909 P hPs) dist_nonneg hS0.le
      linarith
    show dist (w.v040221 P v2) ((x P ⊞₂ ϱ • w760178.top (w.A.res P)) ⊞₂ ϱ • w760178.v480196 (w.A.res P)) ≤ g P + (δ + S⁻¹ ^ 12)
    have e1 := dist_triangle (w.v040221 P v2) (w.v040221 P v1 ⊞₂ w.v040221 P (ϱ • (w760178.g • n0)))
      ((x P ⊞₂ ϱ • w760178.top (w.A.res P)) ⊞₂ ϱ • w760178.v480196 (w.A.res P))
    have e2 := w933315 (w.v040221 P v1) (w.v040221 P (ϱ • (w760178.g • n0))) (x P ⊞₂ ϱ • w760178.top (w.A.res P))
      (ϱ • w760178.v480196 (w.A.res P))
    have w694113 := dist_triangle (w.v040221 P v1) (w.v040221 P y ⊞₂ w.v040221 P (ϱ • (w760178.g • t0))) (x P ⊞₂ ϱ • w760178.top (w.A.res P))
    have w033666 := w933315 (w.v040221 P y) (w.v040221 P (ϱ • (w760178.g • t0))) (x P) (ϱ • w760178.top (w.A.res P))
    linarith

end w920300.v493898
