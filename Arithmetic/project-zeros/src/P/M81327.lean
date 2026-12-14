module
public import P.M08298
import P.M64312
import P.M34049
import P.M46911
import P.M30227
import P.M94734

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w182047

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

structure w111917 (S S₁ δ : ℝ) : Prop where
  w890057 : 10 ^ 9 ≤ S₁
  w252365 : S₁ ^ 8 ≤ S
  w458423 : 1 / (4 * S₁) ≤ δ
  w922889 : δ ≤ 1
  w644784 : ∃ ω : v052466, S ^ 140 ≤ ω.Λ

namespace w111917

variable {S S₁ δ : ℝ}

theorem w758356 (hr : w111917 S S₁ δ) : S₁ ^ 5 ≤ S := by
  have h1 : (1 : ℝ) ≤ S₁ := by linarith [hr.w890057]
  exact le_trans (pow_le_pow_right₀ h1 (by norm_num)) hr.w252365

theorem v487102 (hr : w111917 S S₁ δ) :
    1 ≤ S₁ ∧ 8 * S₁ ≤ S ∧ 100 ≤ S ∧ 0 < δ ∧ 1 / S ≤ δ ∧ 1 ≤ Real.log S ∧ 1 ≤ 4 * S₁ * δ := by
  have hS₁ := hr.w890057
  have h1 : (1 : ℝ) ≤ S₁ := by linarith
  have h5 := hr.w758356
  have h4 : 8 * S₁ ≤ S₁ ^ 5 := by
    have : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ ^ 1 := (pow_one S₁).symm
        _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hS : 8 * S₁ ≤ S := h4.trans h5
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hr.w458423
  refine ⟨h1, hS, by linarith, w522544, ?_, ?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith : 4 * S₁ ≤ S)) hr.w458423
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · have h := hr.w458423
    rw [div_le_iff₀ (by positivity)] at h
    linarith

theorem w115411 (hr : w111917 S S₁ δ) : 4 * S₁ ^ 6 * Real.log S ≤ S / 2 := by
  obtain ⟨h1, -, hS, -, -, -, -⟩ := hr.v487102
  have hS₁ := hr.w890057
  have w376869 := hr.w252365
  have hp : 0 < S₁ ^ 8 := by positivity
  have w463900 : Real.log S ≤ 8 * S₁ + S / S₁ ^ 8 := by
    have e : S = S₁ ^ 8 * (S / S₁ ^ 8) := by field_simp
    have ht : 0 < S / S₁ ^ 8 := by positivity
    rw [e, Real.log_mul hp.ne' ht.ne', Real.log_pow, ← e]
    have := Real.log_le_sub_one_of_pos (show 0 < S₁ by linarith)
    have := Real.log_le_sub_one_of_pos ht
    push_cast
    linarith
  have e2 : S₁ ^ 6 * (S / S₁ ^ 8) = S / S₁ ^ 2 := by field_simp
  have w911673 : 0 ≤ S₁ ^ 6 := by positivity
  have hA : S₁ ^ 6 * Real.log S ≤ 8 * S₁ ^ 7 + S / S₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left w463900 w911673
    rw [mul_add, e2] at this
    nlinarith
  have hB : 128 * S₁ ^ 7 ≤ S₁ ^ 8 := by
    have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 7)
    calc 128 * S₁ ^ 7 ≤ S₁ * S₁ ^ 7 := this
      _ = S₁ ^ 8 := by ring
  have hC : 16 * (S / S₁ ^ 2) ≤ S := by
    rw [div_eq_mul_inv]
    have hi : S₁⁻¹ ^ 2 ≤ 1 / 16 := by
      rw [inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have : 16 * (S * (S₁ ^ 2)⁻¹) = S * (16 * (S₁ ^ 2)⁻¹) := by ring
    rw [this, ← inv_pow]
    nlinarith
  nlinarith

end w111917

theorem w478178 {S S₁ δ : ℝ} (hr : w111917 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.v090508 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {Θ : Type} {Z : w131897 → Θ} (w512847 : Loc Z) {σ : ℝ}
    (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁) (hH : H Z ≤ σ ^ 2) {η : ℝ} (hη : 1 / S ≤ η) (w387727 : η ≤ 1) :
    w.v090508 (x ⊞₂ ρ • w851296 w.A.tow058570 Z) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.w644784
  obtain ⟨h1, w316344, hS, w522544, hinv, w239942, w749463⟩ := hr.v487102
  have hS₁ := hr.w890057
  have h5 := hr.w758356
  have hδ1 := hr.w922889
  obtain ⟨s, hs, w361782, -⟩ := w254753 w.w727006 w512847 hσ w522544 hδ1 hH
  have w401770 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have w713722 : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ w522544]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) w522544)).trans (by linarith)
  have w178860 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  set w452652 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have w406622 : 0 ≤ w452652 := by positivity
  have w984859 : w452652 ≤ 100 * S₁ ^ 3 := by
    have : w452652 ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have w889510 : ρ * w452652 ≤ 100 * S₁ ^ 4 := by
    calc ρ * w452652 ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ w984859 w406622 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have w759598 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have w224482 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have w827815 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := w429240 w.w727006 ω hS hη w387727 (by linarith) (by linarith) (by linarith)
    (by linarith) w827815 hr' (IsRat.smul w.w727006 hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * w452652 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have w262360 : 0 ≤ Real.log S := by linarith
    have w428469 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have w777271 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * w452652 + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul w777271 w239942 (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * w452652 + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) w262360
    nlinarith
  · show dist u (x ⊞₂ ρ • w851296 w.A.tow058570 Z) ≤ o + ρ * δ + η
    have e1 := w903466.w933315 r (ρ • s) x (ρ • w851296 w.A.tow058570 Z)
    rw [w903466.v039638] at e1
    have e2 := mul_le_mul_of_nonneg_left w361782 w401770
    have w694113 := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • w851296 w.A.tow058570 Z)
    nlinarith

theorem w981866 {S S₁ δ : ℝ} (hr : w111917 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.v090508 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η)
    (w387727 : η ≤ 1) :
    w.v090508 (w831599 Z x) (R + η) (D + 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S) (o + 2 * η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.w644784
  obtain ⟨h1, w316344, hS, -, -, w239942, -⟩ := hr.v487102
  have w458178 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have w750531 : 1 ≤ 8 * S₁ * η := by
    have h := hη
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hinv : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) w316344) hη
  have hS₁ := hr.w890057
  have h5 := hr.w758356
  set a : ℝ := 2 * S₁ / η with ha
  have ha0 : 0 ≤ a := by positivity
  have haS : a ≤ 16 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ w458178]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have w595136 : 0 < N := Nat.succ_pos _
  have w984532 : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have w729679 : (N : ℝ) ≤ 256 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have e1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have e2 : a ^ 2 ≤ (16 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have w428469 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
  have w095809 : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have w711608 : 300 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (300 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 300 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have w790653 : (N : ℝ) ≤ S := by linarith
  obtain ⟨u, hu, hud, -⟩ := w917266 w.w727006 ω hS hinv w387727 (by linarith) hD w512847 hr' w595136 w790653
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt w984532
  have w494859 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast w595136)
  have w257096 : a * η = 2 * S₁ := by rw [ha]; field_simp
  have w424751 : 2 * R / Real.sqrt N ≤ η := by
    rw [div_le_iff₀ w494859]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have w262360 : 0 ≤ Real.log S := by linarith
    have w751008 : (N : ℝ) * (R + 1) ≤ (256 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with     h0 | h0
      · exact mul_le_mul w729679 (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0     := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (256 * S₁ ^ 4 + 2)    * (S₁ + 1) := by positivity
        linarith
    have e1 : (256 * S₁ ^ 4 + 2) * (S₁   + 1) ≤ 260 * S₁ ^ 5 := by nlinarith
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w751008.trans e1)
      (by norm_num : (0 : ℝ) ≤ 4 * 10    ^ 5)) w262360
    nlinarith
  · have e1 := v155653.w646289 Z r x
    have e2 := dist_triangle u (w831599 Z r) (w831599 Z x)
    linarith

end w920300.v477383.w182047
