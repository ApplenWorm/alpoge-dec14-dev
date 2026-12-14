module

public import P.M77540

@[expose] public section

open Filter Topology Set
namespace w357961.v767560.w372068
variable {X : Type*} [MetricSpace X] [v767560 X]

def v970510 (z x y : X) (t : ℝ) : Prop :=
  dist z (w281695 x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem v970510.symm {z x y : X} {t : ℝ} (h : v970510 z x y t) (ht : t ∈ Icc (0:ℝ) 1) : v970510 z y x (1 - t) := by
  rw [v970510, ← w286529 x y ht, h, dist_comm y x]
  ring

theorem v970510.v558824 {z x y : X} {τ t : ℝ} (h : v970510 z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    v970510 z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := w832102 x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [w643257, mul_zero, zero_add] at e
  have w621878 := w773463 x (w281695 x y t) z hr
  rw [e, h, w525881 x y ht] at w621878
  exact le_antisymm (w773463 x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem v970510.all {z x y : X} {τ t : ℝ} (h : v970510 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    v970510 z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.v558824 hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).v558824 (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem v970510.v041209 {z x y : X} (h : v970510 z x y (1 / 2)) : v970510 y z x (1 / 2) := by
  have w364845 : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (w773463 z x y w325004) ?_
  rw [v970510] at h
  have hzu := w525881 z x w325004
  have hxu := w038080 z x w325004
  generalize w281695 z x (1 / 2) = u at hzu hxu ⊢
  have hz := w773463 u y z w364845
  have hx := w773463 u y x w364845
  have hy := w038080 u y w364845
  generalize w281695 u y (1 / 3) = q at hz hx hy
  have hq := w773463 x y q w325004
  have w631905 := dist_triangle z q (w281695 x y (1 / 2))
  have hP : 0 ≤ dist z (w281695 x y (1 / 2)) := dist_nonneg
  generalize w281695 x y (1 / 2) = p at h hq w631905 hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP w631905 2
  have w502249 : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem w566459 : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem v970510.v670033 {z x y : X} {τ t : ℝ} (h : v970510 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    v970510 y z x t := (h.all hτ w325004).v041209.all w566459 ht

theorem w715077 {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : v970510 z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (w281695 z x s) (w281695 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : v970510 y z x s := h.v670033 hτ hs
  have h₂ : v970510 y z x (1 / 2 * s) := h.v670033 hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := w832102 z x (left_mem_Icc.2 zero_le_one) hs w325004
  rw [w643257, mul_zero, zero_add] at e
  have h₃ : v970510 y z (w281695 z x s) (1 / 2) := by
    rw [v970510, e, h₂, h₁, w525881 z x hs]
    ring
  have h₄ := (h₃.v670033 w566459 (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [v970510, ← w286529 z y ht, dist_comm (w281695 z x s) y, h₁, dist_comm (w281695 z x s) z,
    w525881 z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end w357961.v767560.w372068
