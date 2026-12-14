import P.M65151

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem w090384 (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem w454120 (T : Finset (FinitePlace F)) :
    Real.log (w285502 T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold w285502
  exact Real.log_prod fun v _ => w090384 v

theorem w997145 (T : Finset (FinitePlace F)) : 0 ≤ Real.log (w285502 T) := by
  rw [w454120]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem w104965 {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (w285502 T) ≤ w940780 T a := by
  rw [w454120, ← Finset.sum_sub_distrib]
  unfold w940780
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

theorem w570099 : w696932 := by
  intro w939421 w119855 N q d t u hN F _ _ hd B hB T w254510 w461042 y hy c a J hc hw w573381 hvol w513829 ξ hξ w573418
  simp only [w604560, w298913] at w513829
  push_cast at w513829
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := w997145 T
  have hB1 : 0 ≤ Real.log (w715702 B) := Real.log_nonneg (le_max_left _ _)
  have w133326 : 0 ≤ w386711 T B := by unfold w386711; linarith
  have w767044 : w758976 B ≤ w386711 T B := by unfold w758976 w386711; linarith
  have w112154 : Real.log (w285502 T) ≤ w386711 T B := by unfold w386711; linarith
  have w110546 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (w939421 N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA w133326
  have h2 := mul_le_mul_of_nonneg_left w112154 (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left w767044 hA
  have h5 := mul_le_mul_of_nonneg_left w112154 (Nat.cast_nonneg (α := ℝ) (w458572 N q (2 * t + 1)))
  have w911673 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (w458572 N q (2 * t + 1))) w133326
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) w133326
  have w632629 : 0 ≤ J := by linarith
  have w213934 : J ≤ (d : ℝ) * J := le_mul_of_one_le_left w632629 w110546
  have w944431 : Real.log (w285502 T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine w119855 N q d (2 * t + 1) u hN F hd B hB T w254510 w461042 y hy c a J hc hw w573381 ?_ (by linarith)
      (by linarith) ξ hξ w573418
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := w104965 T a
    linarith

end w403962.w560503.w338905
