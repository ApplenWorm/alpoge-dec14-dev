module
public import P.M18188

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem w094674 (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    log (2 * x) ^ 2 ≤ 72 * ((n : ℝ) + 1) ^ 2 * x ^ (1 / ((n : ℝ) + 1) / 3) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1) / 3 with w262948
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε : 0 < ε := by positivity
  have w316566 : ε ≤ 1 := by
    rw [w262948, div_le_one (by norm_num), div_le_iff₀ hn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have w951793 : 0 < 2 * x := by linarith
  have w463900 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div w951793.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add w951793, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  have w619698 : (2 : ℝ) ^ ε ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) w316566
  have hinv : 2 / ε = 6 * ((n : ℝ) + 1) := by
    rw [w262948]
    field_simp
    ring
  have w142874 : 0 ≤ x ^ ε := by positivity
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ w463900 h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp
    _ ≤ 2 * (2 / ε) ^ 2 * x ^ ε := by
      apply mul_le_mul_of_nonneg_right _ w142874
      exact mul_le_mul_of_nonneg_right w619698 (sq_nonneg _)
    _ = 72 * ((n : ℝ) + 1) ^ 2 * x ^ ε := by
      rw [hinv]
      ring

private theorem w191284 {x : ℝ} (hx : 0 ≤ x) : x ^ (1 / 6 : ℝ) ≤ x + 1 := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

private theorem w009892 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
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

private theorem w517337 (W : WeierstrassCurve ℤ) :
    w019674 (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold w019674
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

theorem w297190 : w268747 := by
  intro c P S hLE hCB w602676 hML w468990 w982678 w751939 w707638 n W L M f ⟨hΔ, w159613, hper, hM, hcoeff⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with w930953
  have w522544 : 0 < δ := by positivity
  have hE := hLE W hΔ w159613
  have hN := w602676 W M f _ hΔ hE hcoeff
  obtain ⟨k, w578897, w633647, w967363⟩ := hML W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, w348618⟩ := w468990 M f _ k L hM w578897 (by simp [hE.2.1]) hcoeff w967363
  refine ⟨k, D, w578897, w967363, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w646646 : (0 : ℝ) < M := by linarith
  have hk : (k : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3)) := by
    calc (k : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) w633647 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (w094674 n hMr) (sq_nonneg _)
  have he : (1 : ℝ) / (((3 * n + 2 : ℕ) : ℝ) + 1) = δ / 3 := by
    rw [w930953]
    push_cast
    field_simp
    ring
  have hPf : w105180 f ≤ (P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    have h := w982678 (3 * n + 2) M f _ hM hcoeff (hCB W _ hE)
    rwa [he] at h
  set sz := w019674 (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < sz := w009892 hΔ
  have hNM : (w445573 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have w886785 : sz ≤ (S n : ℝ) * (w445573 W : ℝ) ^ (6 + δ) :=
    (w517337 W).trans (w707638 n W hΔ w159613)
  have w214926 : sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
    calc sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) * (w445573 W : ℝ) ^ (6 + δ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow hS0.le w886785 (by norm_num)
      _ = (S n : ℝ) ^ (1 / 6 : ℝ) * (w445573 W : ℝ) ^ (1 + δ / 6) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
        apply mul_le_mul (w191284 (by positivity)) _ (by positivity)
          (by positivity)
        calc (w445573 W : ℝ) ^ (1 + δ / 6) ≤ (M : ℝ) ^ (1 + δ / 6) :=
              Real.rpow_le_rpow (by positivity) hNM (by positivity)
          _ ≤ (M : ℝ) ^ (1 + δ / 3) := Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  have hA := w751939 _ L hper
  have w871604 : 0 < sz ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have w059416 : 0 < sz ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have w921895 : 0 < w584664 L := by linarith
  have hA1 : 1 ≤ 2 * sz ^ (1 / 6 : ℝ) * w584664 L := by
    have hinv : sz ^ (1 / 6 : ℝ) * sz ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * w584664 L ≤
      4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
        ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by
    calc (D : ℝ) * w584664 L ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * w105180 f := w348618
      _ ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have w462571 : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add w646646, ← Real.rpow_add w646646]
    ring_nf
  have hpi : 8 * π ^ 2 ≤ 80 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have w220781 : 0 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
      ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ) := by positivity
  calc (D : ℝ) ≤ D * (2 * sz ^ (1 / 6 : ℝ) * w584664 L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * sz ^ (1 / 6 : ℝ) * (D * w584664 L) := by ring
    _ ≤ 2 * (((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
            ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (mul_nonneg (Nat.cast_nonneg _) w921895.le) (by positivity)
    _ = 8 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := by
      rw [← w462571]
      ring
    _ ≤ 80 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := mul_le_mul_of_nonneg_right hpi w220781
    _ = (w383643 c P S n : ℝ) * (M : ℝ) ^ (2 + δ) := by
      simp only [w383643]
      push_cast
      ring

end w387988
