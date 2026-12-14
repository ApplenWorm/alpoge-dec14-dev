module
public import P.M74964

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace w967435

theorem w454904 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → log (2 * x) ^ 2 ≤ K * x ^ ε := by
  refine ⟨2 ^ ε * (2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have w951793 : 0 < 2 * x := by linarith
  have w463900 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div w951793.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add w951793, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ w463900 h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp

theorem w385129 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < w019674 (W.map (Int.castRingHom ℂ)) := by
  unfold w019674
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  by_contra h
  have w110434 : W.c₄ = 0 := by
    by_contra w713276
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₄‖ := norm_pos_iff.mpr (by simpa using w713276)
    exact h ((pow_pos h0 3).trans_le (le_max_left _ _))
  have w458281 : W.c₆ = 0 := by
    by_contra w713276
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₆‖ := norm_pos_iff.mpr (by simpa using w713276)
    exact h ((pow_pos h0 2).trans_le (le_max_right _ _))
  have hrel := W.c_relation
  rw [w110434, w458281] at hrel
  apply hΔ
  omega

theorem w245053 (W : WeierstrassCurve ℤ) :
    w019674 (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold w019674
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

end w967435

open w967435

theorem w181878 : w967435 := by
  intro hLE hCB w602676 hML w468990 w982678 w751939 w707638 δ hδ
  obtain ⟨C₁, hC₁⟩ := hML
  obtain ⟨C₂, hC₂⟩ := w982678 (δ / 3) (by positivity)
  obtain ⟨C₃, w512983⟩ := w707638 (2 * δ) (by positivity)
  obtain ⟨K, hK0, hK⟩ := w454904 (ε := δ / 3) (by positivity)
  refine ⟨8 * π ^ 2 * (C₁ ^ 2 * K) * max C₂ 0 * max C₃ 1 ^ (1 / 6 : ℝ), ?_⟩
  rintro W L M f ⟨hΔ, w159613, hper, hM, hcoeff⟩
  have hE := hLE W hΔ w159613
  have hN := w602676 W M f _ hΔ hE hcoeff
  obtain ⟨c, hc1, w772902, w860387⟩ := hC₁ W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, w348618⟩ := w468990 M f _ c L hM hc1 (by simp [hE.2.1]) hcoeff w860387
  refine ⟨c, D, hc1, w860387, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w646646 : (0 : ℝ) < M := by linarith
  have hc : (c : ℝ) ^ 2 ≤ C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3) := by
    calc (c : ℝ) ^ 2 ≤ (C₁ * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) w772902 2
      _ = C₁ ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (K * (M : ℝ) ^ (δ / 3)) := mul_le_mul_of_nonneg_left (hK _ hMr) (sq_nonneg _)
      _ = _ := by ring
  have hP : w105180 f ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) :=
    (hC₂ M f _ hM hcoeff (hCB W _ hE)).trans (by gcongr; exact le_max_left _ _)
  set S := w019674 (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < S := w385129 hΔ
  have hNM : (w445573 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have w886785 : S ≤ max C₃ 1 * (w445573 W : ℝ) ^ (6 + 2 * δ) :=
    (w245053 W).trans ((w512983 W hΔ w159613).trans (by gcongr; exact le_max_left _ _))
  have w214926 : S ^ (1 / 6 : ℝ) ≤ max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    calc S ^ (1 / 6 : ℝ) ≤ (max C₃ 1 * (w445573 W : ℝ) ^ (6 + 2 * δ)) ^ (1 / 6 : ℝ) := by
          gcongr
      _ = max C₃ 1 ^ (1 / 6 : ℝ) * (w445573 W : ℝ) ^ (1 + δ / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr
  have hA := w751939 _ L hper
  have w871604 : 0 < S ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have w059416 : 0 < S ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have w921895 : 0 < w584664 L := by linarith
  have hA1 : 1 ≤ 2 * S ^ (1 / 6 : ℝ) * w584664 L := by
    have hinv : S ^ (1 / 6 : ℝ) * S ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * w584664 L ≤
      4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by
    have hY : 0 ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) := by
      have := le_max_right C₂ 0
      positivity
    calc (D : ℝ) * w584664 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f := w348618
      _ ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have w462571 : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add w646646, ← Real.rpow_add w646646]
    ring_nf
  calc (D : ℝ) ≤ D * (2 * S ^ (1 / 6 : ℝ) * w584664 L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * S ^ (1 / 6 : ℝ) * (D * w584664 L) := by ring
    _ ≤ 2 * (max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (by positivity) (by positivity)
    _ = _ := by
      rw [← w462571]
      ring

end w387988
