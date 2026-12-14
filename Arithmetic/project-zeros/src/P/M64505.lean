module

public import P.M51952
public import P.M40518
public import P.M55829

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865 w903466

variable {A : v746865} (d : v622112 A)

theorem w598265 (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem w552000 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem w185867 {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

theorem w377493 {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) : Real.log (2 * m) ≤ Real.log (2 * H * m) := by
  apply Real.log_le_log (by positivity)
  nlinarith

theorem w326827 {k : ℕ} (E : w494126 A k) (ν : v001272 A) :
    ∑ v, -d.w664959 ν (E.z v) - 360 * E.w492462 ^ 2 * (2 * Real.log (2 * E.H * E.w492462)) ≤
      d.w733565 ν (E.w915440 (2 * E.w492462)) := by
  have h := w982506.w833699 E d ν (le_refl (2 * E.w492462))
  rcases Nat.eq_zero_or_pos E.w492462 with h0 | hR
  · simp only [h0, Nat.cast_zero, mul_zero] at h ⊢
    simpa using h
  · have hR1 : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast w982506.w587268 E hR
    have hl := w185867 hH hR1
    push_cast at h
    nlinarith

theorem w002218 {C : ℝ} (hC : 920 ≤ C) : d.w279483 C := by
  intro k E p hc hp
  have hpe := (w744163 d (le_refl 200) E p (v001272.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  simp only [w945367, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.w772610, d.w115126] at hpe
  have hg := w326827 d E (v001272.triv A)
  simp only [d.w772610, d.w115126, Finset.sum_neg_distrib] at hg
  have w774704 := w552000 p
  have hn : 0 ≤ ht p * w225675 (E.v892529 (v385319 p)) ^ 2 := mul_nonneg w774704 (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.w492462 with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast w982506.w587268 E hR
    have hl := w377493 hH hR1
    have w308160 : 0 ≤ Real.log (2 * E.H  * E.w492462) := Real.log_nonneg (by nlinarith)
    have hsq : (1 : ℝ) ≤ (E.w492462 : ℝ) ^ 2 := by nlinarith
    have h1 : 200 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.w492462) ≤ 200 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by
      have := mul_le_mul_of_nonneg_left   hl (by positivity : (0 : ℝ) ≤ 200 * E.w492462 ^ 2)
      linarith
    have h2 : 920 * ((E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)) ≤ C * ((E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)) :=
      mul_le_mul_of_nonneg_right hC (by   positivity)
    nlinarith

end w883580.v602443
