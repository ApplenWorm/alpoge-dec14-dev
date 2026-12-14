module
public import P.M98327
import P.M47648

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

private lemma w130966 {a : ℤ} {H : ℝ} (hH : 1 ≤ H) (ha : |(a : ℝ)| ≤ H) :
    logHeight₁ (a : ℚ) ≤ Real.log H := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le ha hH

theorem w711202 {n H : ℕ} {φ : ℤ[X]} {m x y : ℤ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hφ : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0) (hy : y ≠ 0) :
    ∑ j, logHeight₁ (w223173 n φ m j) + ∑ l, logHeight₁ (w848329 x y l) ≤
      ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
        4 * Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
  have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hy
  have w755455 : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have w167360 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : 1 ≤ max |(x : ℝ)| |(y : ℝ)| := hy1.trans w167360
  have w889174 : (1 : ℝ) ≤ 2 * max |(x : ℝ)| |(y : ℝ)| := by linarith
  have hx' := abs_le.mp w755455
  have hy' := abs_le.mp w167360
  have w525932 : ∑ j, logHeight₁ (w223173 n φ m j) ≤
      ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hc : ∑ i : Fin (n + 1), logHeight₁ (w223173 n φ m (Sum.inl i)) ≤
        ∑ _i : Fin (n + 1), Real.log H := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine w130966 (by exact_mod_cast hH) ?_
      rw [← Int.cast_abs]; exact_mod_cast hφ i
    have hmm : logHeight₁ (w223173 n φ m (Sum.inr 0)) ≤ Real.log |(m : ℝ)| :=
      w130966 (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm) le_rfl
    have hnn : logHeight₁ (w223173 n φ m (Sum.inr 1)) ≤ Real.log n := by
      have h := w130966 (a := (n : ℤ)) (H := (n : ℝ)) (by exact_mod_cast hn)
        (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)])
      simpa [w223173] using h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    push_cast at hc
    linarith
  have w167635 : ∑ l, logHeight₁ (w848329 x y l) ≤ 4 * Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
    have h0 : logHeight₁ (w848329 x y (Sum.inl default)) ≤
        Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) :=
      w130966 w889174 (by linarith)
    have h1 : logHeight₁ (w848329 x y (Sum.inr 0)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) :=
      w130966 w889174 (by linarith)
    have h2 : logHeight₁ (w848329 x y (Sum.inr 1)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
      have h := w130966 (a := x + 1) w889174
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [w848329] using h
    have h3 : logHeight₁ (w848329 x y (Sum.inr 2)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
      have h := w130966 (a := y + 1) w889174
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [w848329] using h
    linarith
  linarith

end w387988.Integral
