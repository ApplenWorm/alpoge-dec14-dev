module
public import P.M66928
public import P.M10162

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem w200257 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < w019674 (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have w911673 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have w905775 : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have w550517 : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm w911673 (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [w905775, w550517, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h1728] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem w476257 (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : w266749 W L) (hS : 0 < w019674 W) :
    0 < w584664 L ∧ (w584664 L)⁻¹ ≤ 2 * w019674 W ^ (1 / 6 : ℝ) := by
  have h := w914196 W L hL
  have hpos : 0 < w019674 W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have w800715 : 0 < (1 / 2) * (w019674 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have w035544 : 0 < w584664 L := w800715.trans_le h
  refine ⟨w035544, ?_⟩
  rw [inv_le_comm₀ w035544 (by positivity)]
  calc (2 * w019674 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (w019674 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ w584664 L := h

private theorem w474931 (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ≤ 1 + log M := by
  have w646646 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [log_mul (by norm_num) w646646.ne']
  have h2 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem w051832 (w661867 : w339757) (w241927 : w076697) : w106359 := by
  intro W L M f ⟨hΔ, w159613, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : w352087 W a := w943547 W hΔ w159613
  obtain ⟨c, hc1, hcle, hper⟩ := w661867 W L M f a hΔ hL hM ha hf
  have w350689 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, w348618⟩ := w366562 M f a c L hM hc1 w350689 hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  set S := w019674 (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := w200257 W hΔ
  obtain ⟨w035544, hinv⟩ := w476257 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w260099 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have w009678 : (c : ℝ) ^ 2 ≤ 200000 ^ 2 * (1 + log M) ^ 2 := by
    calc (c : ℝ) ^ 2 ≤ (200000 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ ≤ (200000 * (1 + log M)) ^ 2 := by
        have w203211 : 0 ≤ log (2 * (M : ℝ)) := log_nonneg (by linarith)
        gcongr
        exact w474931 M hM
      _ = 200000 ^ 2 * (1 + log M) ^ 2 := by ring
  have hP : w105180 f ≤ 10 * M * (1 + log M) ^ 4 :=
    w241927 M f a hM hf (w644758 W a ha)
  have hP0 : 0 ≤ w105180 f := by
    unfold w105180
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have w920764 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f * (w584664 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ w035544]
    exact w348618
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f * (w584664 L)⁻¹ := w920764
    _ ≤ 4 * π ^ 2 * (200000 ^ 2 * (1 + log M) ^ 2) * (10 * M * (1 + log M) ^ 4) *
          (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 8 * π ^ 2 * 400000000000 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX
    _ = 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by ring

end w387988
