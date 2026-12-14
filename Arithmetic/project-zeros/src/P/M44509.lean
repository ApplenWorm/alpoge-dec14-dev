module

public import P.M47649
public import P.M08186
public import P.M89481
public import P.M95309
public import P.M20260

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem w718083 (w800729 : w883580.w909312 sh) (hD : Nonempty (v478720 sh)) : w636409 sh := by
  obtain ⟨D⟩ := hD
  intro K0
  obtain ⟨C1, w821773⟩ := w787151 w800729 K0
  obtain ⟨w171972, w221389⟩ := D.w201377
  refine ⟨120 * |C1| + |w171972| + 1, fun σ ξ hξ => ?_⟩
  have w218222 : 0 < ξ := by linarith
  set h : ℝ := ξ ^ (17 / 20 : ℝ) with w362091
  have w234943 : 1 ≤ h := Real.one_le_rpow hξ (by norm_num)
  have hh : 0 < h := by linarith
  have w550865 : h ≤ ξ := by
    calc h ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
      _ = ξ := Real.rpow_one ξ
  set z : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.w327473 σ ξ h (2 + t * I) with hz
  set J : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.w327473 σ ξ h (3 / 5 + t * I) with w513829
  have hP := D.w127724 w800729 σ w218222 hh
  have hP' : HasSum (fun pj : ℕ × ℕ => w539749 sh σ pj * w970857 ξ h ((pj.1 : ℝ) ^ pj.2))
      z.re := by
    have := Complex.reCLM.hasSum hP
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
    exact this
  have hzJ : z = w519685 ξ h 1 / Fintype.card G + J := D.w026407 σ w218222 hh
  have w019762 : z.re = (ξ + h / 2) / Fintype.card G + J.re := by
    have e : w519685 ξ h 1 / (Fintype.card G : ℂ) =
        (((ξ + h / 2) / Fintype.card G : ℝ) : ℂ) := by
      rw [w654070 hh.ne']
      push_cast
      ring
    rw [hzJ, Complex.add_re, e, Complex.ofReal_re]
  have hc := w821773 σ ξ h z.re hξ hh w550865 hP'
  have hl := w221389 σ ξ h hξ hh w550865
  have hG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h5 : 0 ≤ ξ ^ (1 / 20 : ℝ) := Real.rpow_nonneg w218222.le _
  have w463900 : Real.log (2 + ξ) ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 + ξ) (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 : (2 + ξ) ^ (1 / 20 : ℝ) ≤ (3 * ξ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (3 * ξ) ^ (1 / 20 : ℝ) = (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) w218222.le
    have h4 : (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have w911673 : (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) / (1 / 20) =
        20 * ((3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ)) := by ring
    calc Real.log (2 + ξ) ≤ (2 + ξ) ^ (1 / 20 : ℝ) / (1 / 20) := h1
      _ ≤ (3 * ξ) ^ (1 / 20 : ℝ) / (1 / 20) := (div_le_div_iff_of_pos_right (by norm_num)).2 h2
      _ ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
          rw [h3, w911673]
          nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  have e1 : h * ξ ^ (1 / 20 : ℝ) = ξ ^ (9 / 10 : ℝ) := by
    rw [w362091, ← Real.rpow_add w218222]
    norm_num
  have e2 : ξ ^ (8 / 5 : ℝ) / h = ξ ^ (3 / 4 : ℝ) := by
    rw [w362091, ← Real.rpow_sub w218222]
    norm_num
  have w694113 : ξ ^ (3 / 4 : ℝ) ≤ ξ ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have w033666 : h ≤ ξ ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have hX : 0 ≤ ξ ^ (8 / 5 : ℝ) := Real.rpow_nonneg w218222.le _
  have w823810 : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  have w747348 : |w169000 sh K0 σ ξ - z.re| ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
    calc |w169000 sh K0 σ ξ - z.re| ≤ C1 * (h + 1) * Real.log (2 + ξ) := hc
      _ ≤ |C1| * (h + 1) * Real.log (2 + ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) (by linarith))
            w823810
      _ ≤ |C1| * (2 * h) * (60 * ξ ^ (1 / 20 : ℝ)) := by
          gcongr
          linarith
      _ = 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
          rw [← e1]
          ring
  have w583709 : |z.re - ξ / Fintype.card G| ≤ ξ ^ (9 / 10 : ℝ) + |w171972| * ξ ^ (9 / 10 : ℝ) := by
    have w574061 : z.re - ξ / Fintype.card G = h / 2 / Fintype.card G + J.re := by
      rw [w019762]
      ring
    have w727708 : |h / 2 / Fintype.card G| ≤ h := by
      rw [abs_of_nonneg (by positivity)]
      calc h / 2 / Fintype.card G ≤ h / 2 := div_le_self (by positivity) hG
        _ ≤ h := by linarith
    have w586233 : |J.re| ≤ |w171972| * ξ ^ (9 / 10 : ℝ) := by
      calc |J.re| ≤ ‖J‖ := Complex.abs_re_le_norm J
        _ ≤ w171972 * ξ ^ (8 / 5 : ℝ) / h := hl
        _ ≤ |w171972| * ξ ^ (8 / 5 : ℝ) / h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self w171972) hX) hh.le
        _ = |w171972| * ξ ^ (3 / 4 : ℝ) := by rw [mul_div_assoc, e2]
        _ ≤ |w171972| * ξ ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left w694113 (abs_nonneg w171972)
    rw [w574061]
    calc |h / 2 / Fintype.card G + J.re| ≤ |h / 2 / Fintype.card G| + |J.re| := abs_add_le _ _
      _ ≤ ξ ^ (9 / 10 : ℝ) + |w171972| * ξ ^ (9 / 10 : ℝ) := add_le_add (w727708.trans w033666) w586233
  calc |w169000 sh K0 σ ξ - ξ / Fintype.card G|
      ≤ |w169000 sh K0 σ ξ - z.re| + |z.re - ξ / Fintype.card G| := abs_sub_le _ _ _
    _ ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) + (ξ ^ (9 / 10 : ℝ) + |w171972| * ξ ^ (9 / 10 : ℝ)) :=
        add_le_add w747348 w583709
    _ = (120 * |C1| + |w171972| + 1) * ξ ^ (9 / 10 : ℝ) := by ring

end w920300
