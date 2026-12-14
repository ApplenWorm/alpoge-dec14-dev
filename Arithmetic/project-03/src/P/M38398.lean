module
public import P.M50044

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w049181 {A : ℕ → ℕ → ℕ → ℕ} (hL : w607082 A) (hP : w961236) (hS : w690174)
    (hM : w852658) (hR : w950716) (hH : w119517) (w143018 : w213007) (hB : w895455) :
    w478865 (w565546 A) := by
  intro k d t F _ _ hd σ α P hP0 w795580 β hβ w713276
  obtain ⟨hM1, w639332⟩ := hM k P hP0 w795580
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with w357003
  have w931902 : 0 < M := by linarith
  obtain ⟨hα0, w066438⟩ := hB.1 F 1 ![α]
  set hh := w802410 ![α] with w730680
  have w420040 : 1 ≤ hh := by linarith
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have w671926 : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (w565546 A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [w565546]; push_cast; ring
  rw [hcast]
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have w496136 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w417679 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := w143018 k P hP0 w795580 (σ α) β hPa hβ (Ne.symm w713276)
    refine le_trans ?_ hsep
    apply mul_le_mul _ w417679 (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P w795580
  have w183632 : ∑ j, σ (w990337 k α j) * (w029893 k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have w745081 := hL (k + 1) d t F hd σ (w990337 k α) (w029893 k P) w183632
  rw [← hsum] at w745081
  have w432456 := hR k P w795580 (σ α) β hβ
  have w144612 : w029893 k P ≠ 0 := by
    intro h; apply w183632; simp [h]
  have hs1 : 1 ≤ w646365 (w029893 k P) := hB.2 _ _ w144612
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (w990337 k α)
  have w462571 := hP F k α
  have w183322 : w802410 (w990337 k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : w802410 (w990337 k α) = hh + (w819823 (w990337 k α) - w819823 ![α]) := by
      simp only [w730680, w802410]; ring
    rw [e1]
    have : (k : ℝ) * w819823 ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) w532320
    nlinarith
  have w115161 := hH F σ α
  rw [hd] at w115161
  set w357067 := max 1 ‖σ α‖ with hHs
  have w974507 : 1 ≤ w357067 := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have w348608 : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have w076856 : 0 ≤ E := by rw [w348608]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ w646365 (w029893 k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) w639332 (by linarith)
  have w186242 : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow w186242.le w931902.le, Real.rpow_def_of_pos w186242, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * w357067 ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * w802410 (w990337 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * w357067 ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * w802410 (w990337 k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * w802410 (w990337 k α))) * w646365 (w029893 k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := w745081
      _ ≤ ‖σ α - β‖ * 2 ^ k * w357067 ^ k * M := w432456
      _ = ‖σ α - β‖ * (2 ^ k * w357067 ^ k * M) := by ring
  have w432643 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [w348608]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add w931902]; ring_nf
  have w119781 : w357067 ^ k ≤ Real.exp ((k : ℝ) * (d * w819823 ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) w115161 k
  have w839788 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log w186242, Real.log_pow]
  have w354342 : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * w357067 ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * w802410 (w990337 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * w819823 ![α]))) := by
          rw [w839788]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * w819823 ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * w802410 (w990337 k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * w802410 (w990337 k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left w183322 w671926
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [w348608]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left w203211 w532320
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * w819823 ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * w819823 ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) w579870
            have := mul_le_mul_of_nonneg_left hc w532320
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right w532320 w203211
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) w420040
          have w911673 : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, w911673]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * w802410 (w990337 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * w357067 ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k * w357067 ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * w357067 ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * w802410 (w990337 k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [w432643]; exact mul_le_mul_of_nonneg_right w354342 (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * w802410 (w990337 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * w357067 ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY

end w439130.v447140.v804606
