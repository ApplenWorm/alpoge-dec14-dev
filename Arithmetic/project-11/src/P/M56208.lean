import P.M96122
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

theorem w972596 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A) (hSP : w108576)
    (hT : w112082) (h0 : w602839) (w368621 : w672945) : w518217 (w645805 A) := by
  intro n d t hn K _ _ hd x hsum w867565
  obtain ⟨T, w254510, w461042, hfr, hN1, w543004⟩ := hSP K n hn x hsum w867565
  obtain ⟨w280896, w414207⟩ := hT K n (by omega) x hsum w867565
  obtain ⟨_, hD0, w146221, _⟩ := w368621 K n 0 (fun _ => 0) T
  have w372449 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have w604590 : 0 ≤ w655385 x := by rw [← hN1]; positivity
  have w152520 : w767044 (w865166 (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have w825919 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have w555781 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (w645805 A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [w645805]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have w171262 : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have w055743 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have w595136 : 0 ≤ Real.log (w285502 T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) w171262
  have w998374 : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left w555781 (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (w285502 T) / (Module.finrank
      ℚ K : ℝ)) :=
    by positivity
  have w934672 : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have w421126 : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases w619423 : (A n d t' : ℝ) * w767044 (w865166 (K := K) n) < v818239 (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum w867565 w619423 T w254510 w461042 hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * v818239 (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * v818239 x := mul_le_mul_of_nonneg_left w280896 (by positivity)
    have w424931 : ((n : ℝ) + 1) * v818239 x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * v818239 x +
        (n.choose 2 : ℝ) * (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have w830572 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have w275933 : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * v818239 x = v818239 x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left w424931 (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have w137697 : (t' : ℝ) * v818239 x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) +
        1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 w595136
    have h3 := mul_le_mul_of_nonneg_right w830572 w421126
    have hfin : (t' : ℝ) * v818239 x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : v818239 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith
  · push_neg at w619423
    rw [w152520] at w619423
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith

end w403962.w560503
