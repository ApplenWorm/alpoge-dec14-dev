module
public import P.M20550
public import P.M52724

@[expose] public section

noncomputable section

namespace w439130.w165611.w451509

open w439130.w165611 w439130.w165611.w099134 NumberField Height Real Module

namespace w064583

theorem w320910 (d J : ℝ) (hd : 1 ≤ d) (w513829 : 0 ≤ J) :
    2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) * J + d ^ 2 * log 2 * J ≤
      (2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2) * J := by
  have hX : 0 ≤ (d ^ 2 + d ^ 4 + d) * J := mul_nonneg (by positivity) w513829
  have w203211 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : 2 * (d - 1) * (d + 1) * ((d ^ 2 + d ^ 4 + d) * J) ≤ 2 * d ^ 2 * ((d ^ 2 + d ^ 4 + d) * J) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hX
  have h2 : d ^ 2 * J * log 2 ≤ d ^ 2 * J * 1 :=
    mul_le_mul_of_nonneg_left w203211 (mul_nonneg (by positivity) w513829)
  nlinarith

end w064583

open w064583 in
theorem w563156 : w064583 := by
  intro hFG w528673 hDL w758293 d F _ _ hd S J w513829 hS hgen
  obtain ⟨T, hTS, hTcard, w614408⟩ := hFG F S hgen
  obtain ⟨c, hc, w411643⟩ := w528673 F T w614408
  obtain ⟨n, hn, hnle, w603886⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := w672007 F T c J w513829 (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := w613633 F _ n hn hnle
  have h1 := hDL F _ w603886 (w598696 F _ n hn w411643)
  have h2 := w758293 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have w463900 := (log_le_log hdisc h1).trans h2
  subst hd
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w632629 : (0 : ℝ) ≤ J := zero_le_one.trans w513829
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) w513829
  have hC := w320910 (finrank ℚ F : ℝ) J w110546 w632629
  have hD : ((w506014 (finrank ℚ F) : ℕ) : ℝ) =
      2 * (finrank ℚ F : ℝ) ^ 2 * ((finrank ℚ F : ℝ) ^ 4 + (finrank ℚ F : ℝ) ^ 2 + finrank ℚ F) +
        (finrank ℚ F : ℝ) ^ 2 := by
    unfold w506014; push_cast; ring
  rw [hD]
  linarith

end w439130.w165611.w451509
