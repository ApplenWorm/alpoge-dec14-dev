module
public import P.M55102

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

private theorem w457945 (n M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hδ1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hn1
  have h2 : (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have w306891 : 16 / (1 / ((n : ℝ) + 1)) ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    field_simp
  calc log (2 * M) ^ 2
      ≤ 16 / (1 / ((n : ℝ) + 1)) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := w883819 _ hδ M hM
    _ = 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by rw [w306891]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by ring

private theorem w199598 (hA : w735541) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : w266749 W L) (hS : 0 < w019674 W) :
    0 < w584664 L ∧ (w584664 L)⁻¹ ≤ 2 * w019674 W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  have hpos : 0 < w019674 W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have w800715 : 0 < (1 / 2) * (w019674 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have w035544 : 0 < w584664 L := w800715.trans_le h
  refine ⟨w035544, ?_⟩
  rw [inv_le_comm₀ w035544 (by positivity)]
  calc (2 * w019674 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (w019674 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ w584664 L := h

theorem w361580 : w843292 := by
  intro c P w998263 hCoeff w661867 w498103 w241927 w512655 n W L M f ⟨hΔ, w159613, hL, hM, hf⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with w930953
  set a := (W.baseChange ℚ).LFunction
  have ha : w352087 W a := w998263 W hΔ w159613
  obtain ⟨c', hc1, hcle, hper⟩ := w661867 W L M f a hΔ hL hM ha hf
  have w350689 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, w348618⟩ := w498103 M f a c' L hM hc1 w350689 hf hper
  refine ⟨c', D, hc1, hper, hD, ?_⟩
  set S := w019674 (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := w385129 W hΔ
  obtain ⟨w035544, hinv⟩ := w199598 w512655 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w931902 : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c' := by positivity
  have w009678 : (c' : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    calc (c' : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (w457945 n M hM) (sq_nonneg _)
  have w354342 : (1 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 + δ / 2 := by
    rw [w930953]
    push_cast
    field_simp
    ring
  have hP : w105180 f ≤ (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2) := by
    have h := w241927 (2 * n + 1) M f a hM hf (hCoeff W a ha)
    rwa [w354342] at h
  have hP0 : 0 ≤ w105180 f := by
    unfold w105180
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have w624089 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add w931902]; ring_nf
  have w920764 : (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * w105180 f * (w584664 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ w035544]
    exact w348618
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ) *
      S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * w105180 f * (w584664 L)⁻¹ := w920764
    _ ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2)) * (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) * S ^ (1 / 6 : ℝ)) := by ring
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) := by rw [w624089]
    _ ≤ 2560 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by
      unfold w858726
      push_cast
      ring

end w387988
