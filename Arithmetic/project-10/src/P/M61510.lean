module
public import P.M91306

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem w385129 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem w883819 (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w889174 : (0 : ℝ) ≤ 2 * M := by positivity
  have w823810 : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have hle : log (2 * M) ≤ (2 * M : ℝ) ^ (δ / 4) / (δ / 4) :=
    log_le_rpow_div w889174 (by positivity)
  calc log (2 * M) ^ 2 ≤ ((2 * M : ℝ) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ w823810 hle 2
    _ = 16 / δ ^ 2 * ((2 * M : ℝ) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
      have hsq : ((2 * M : ℝ) ^ (δ / 4)) ^ 2 = (2 * M : ℝ) ^ (δ / 2) := by
        rw [← rpow_mul_natCast w889174]
        ring_nf
      rw [hsq, mul_rpow (by norm_num) (by positivity)]
      ring

private theorem w199598 (hA : w735541) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : w266749 W L) (hS : 0 < w019674 W) :
    0 < w584664 L ∧ (w584664 L)⁻¹ ≤ 2 * w019674 W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  rw [rpow_neg hS.le] at h
  have w800715 : 0 < (1 / 2) * (w019674 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have w035544 : 0 < w584664 L := w800715.trans_le h
  refine ⟨w035544, ?_⟩
  rw [inv_le_comm₀ w035544 (by positivity)]
  calc (2 * w019674 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (w019674 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ w584664 L := h

theorem w931151 : w593627 := by
  intro w998263 hCoeff w661867 w498103 w241927 w512655 δ hδ
  obtain ⟨w145145, w906346⟩ := w661867
  obtain ⟨w686899, w222260⟩ := w241927 (δ / 2) (by positivity)
  refine ⟨4 * π ^ 2 * (w145145 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max w686899 0 * 2, ?_⟩
  intro W L M f ⟨hΔ, w159613, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : w352087 W a := w998263 W hΔ w159613
  obtain ⟨c, hc1, hcle, hper⟩ := w906346 W L M f a hΔ hL hM ha hf
  have w350689 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, w348618⟩ := w498103 M f a c L hM hc1 w350689 hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  have hS := w385129 W hΔ
  obtain ⟨w035544, hinv⟩ := w199598 w512655 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w931902 : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have w009678 : (c : ℝ) ^ 2 ≤ w145145 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2)) := by
    calc (c : ℝ) ^ 2 ≤ (w145145 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = w145145 ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (w883819 δ hδ M hM) (sq_nonneg _)
  have hP : w105180 f ≤ max w686899 0 * (M : ℝ) ^ (1 + δ / 2) :=
    (w222260 M f a hM hf (hCoeff W a ha)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hP0 : 0 ≤ w105180 f := by
    unfold w105180
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have w624089 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add w931902]; ring_nf
  have w920764 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f * (w584664 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ w035544]
    exact w348618
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f * (w584664 L)⁻¹ := w920764
    _ ≤ 4 * π ^ 2 * (w145145 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2))) *
          (max w686899 0 * (M : ℝ) ^ (1 + δ / 2)) *
          (2 * w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 4 * π ^ 2 * (w145145 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max w686899 0 * 2 *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) *
          w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) := by ring
    _ = _ := by rw [w624089]

end w387988
