module

public import P.M77540

@[expose] public section

open Filter Topology Set
namespace w357961.v767560.w372068
variable {X : Type*} [MetricSpace X] [v767560 X]

def v970510 (z x y : X) (t : ℝ) : Prop :=
  dist z (w281695 x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem v970510.symm {z x y : X} {t : ℝ} (h : v970510 z x y t) (ht : t ∈ Icc (0:ℝ) 1) :
    v970510 z y x (1 - t) := by
  unfold v970510 at *
  rw [← w286529 x y ht, h, dist_comm y x]
  ring

theorem v970510.v558824 {z x y : X} {τ t : ℝ} (h : v970510 z x y τ) (h0 : 0 < τ) (hle : τ ≤ t)
    (h1 : t ≤ 1) : v970510 z x y t := by
  have w846707 : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨w846707.le, h1⟩
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 w846707, (div_le_one w846707).2 hle, (div_mul_cancel₀ τ w846707.ne').symm⟩
  have hg : w281695 x (w281695 x y t) u = w281695 x y (u * t) := by
    simpa [w643257] using w832102 x y (r := 0) ⟨le_rfl, zero_le_one⟩ ht ⟨hu0.le, hu1⟩
  have h2 := w773463 x (w281695 x y t) z ⟨hu0.le, hu1⟩
  unfold v970510 at *
  rw [hg, w525881 x y ht, h] at h2
  exact le_antisymm (w773463 x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem v970510.all {z x y : X} {τ t : ℝ} (h : v970510 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : v970510 z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.v558824 hτ.1 hle ht.2
  · have hs := (h.symm (Ioo_subset_Icc_self hτ)).v558824 (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])
    simpa using hs.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma w878656 {N E K : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, N ≤ E + t * K) : N ≤ E := by
  refine ge_of_tendsto (?_ : Tendsto (fun t : ℝ => E + t * K) (𝓝[>] 0) (𝓝 E)) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => E + t * K).tendsto' 0 E (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using h t ht

theorem w566459 : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem v970510.v041209 {z x y : X} (h : v970510 z x y (1 / 2)) : v970510 y z x (1 / 2) := by
  unfold v970510
  refine le_antisymm (w773463 z x y w325004) ?_
  apply w878656 (K := dist y (w281695 z x (1 / 2)) * dist x y
    + (dist z y ^ 2 + 3 * dist x y ^ 2 - dist z x ^ 2) / 4)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  obtain ⟨p, hp⟩ : ∃ p, p = w281695 x y t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = w281695 z p (1 / 2) := ⟨_, rfl⟩
  have hE : dist z p ^ 2
      = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
    hp ▸ h.all w566459 ht'
  have hxp : dist x p = t * dist x y := hp ▸ w525881 x y ht'
  have hX := w773463 z p x w325004
  have hL := w773463 x y r ht'
  have hrp : dist r p = (1 - 1 / 2) * dist z p := hr ▸ w038080 z p w325004
  have hrn : dist r (w281695 z x (1 / 2)) ≤ 1 / 2 * dist p x := hr ▸ w295421 z p x w325004
  rw [← hp, hrp] at hL
  rw [← hr, hxp, dist_comm x z, dist_comm x r] at hX
  have w762986 : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [hL, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), hE]
  have w631905 : dist y r ≤ dist y (w281695 z x (1 / 2)) + 1 / 2 * (t * dist x y) := by
    linarith [dist_triangle y (w281695 z x (1 / 2)) r, dist_comm r (w281695 z x (1 / 2)), dist_comm p x]
  rw [dist_comm y z, dist_comm y x]
  nlinarith [pow_le_pow_left₀ dist_nonneg w631905 2, w762986, hE]

theorem v970510.v670033 {z x y : X} {τ t : ℝ} (h : v970510 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : v970510 y z x t :=
  (h.all hτ w325004).v041209.all w566459 ht

theorem w715077 {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : v970510 z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (w281695 z x s) (w281695 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have w344415 : s / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg : w281695 z (w281695 z x s) (1 / 2) = w281695 z x (s / 2) := by
    simpa [w643257, div_eq_inv_mul] using
      w832102 z x (r := 0) ⟨le_rfl, zero_le_one⟩ hs w325004
  have e2 : dist y (w281695 z x s) ^ 2 = _ := h.v670033 hτ hs
  have hA : v970510 y z (w281695 z x s) (1 / 2) := by
    have e1 : dist y (w281695 z x (s / 2)) ^ 2 = _ := h.v670033 hτ w344415
    unfold v970510
    rw [hg, e1, e2, w525881 z x hs]
    ring
  have hR : dist (w281695 z x s) (w281695 y z (1 - t)) ^ 2 = _ :=
    hA.v670033 w566459 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [w286529 z y ht, hR, dist_comm (w281695 z x s) y, e2, dist_comm (w281695 z x s) z,
    w525881 z x hs, dist_comm y z, dist_comm y x]
  ring

end w357961.v767560.w372068
