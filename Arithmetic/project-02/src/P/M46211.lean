import P.M90662

noncomputable section

namespace w439130.w705092.w897473

open NumberField Height Module Polynomial
open v746865
open w439130.w705092.v746865

namespace w005522

theorem w228978 {x y S B₀ c e μ t : ℝ} (ht : 0 < t) (w038255 : t ≤ 1) (hc : c = 1 - t)
    (he : e = μ * t / 4) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + e) * (S + y) + B₀) (hyx : y ≤ c * x) :
    x - y ≤ (1 + 7 * μ / 12) * S + 2 * |B₀| := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hB : B₀ ≤ |B₀| := le_abs_self B₀
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  have h1 : c * x ≤ c * ((1 + e) * (S + y) + B₀) := mul_le_mul_of_nonneg_left hx hc0
  have h2 : c * (1 + e) ≤ 1 - 3 * t / 4 := by
    rw [hc, he]; nlinarith [mul_pos hμ0 ht, mul_nonneg (mul_nonneg hμ0.le ht.le) ht.le]
  have h3 : c * B₀ ≤ |B₀| := by
    calc c * B₀ ≤ c * |B₀| := mul_le_mul_of_nonneg_left hB hc0
      _ ≤ 1 * |B₀| := mul_le_mul_of_nonneg_right hc1 hB0
      _ = |B₀| := one_mul _
  have w047883 : 0 ≤ S + y := by linarith
  have h4 : c * (1 + e) * (S + y) ≤ (1 - 3 * t / 4) * (S + y) :=
    mul_le_mul_of_nonneg_right h2 w047883
  have h5 : y ≤ (1 - 3 * t / 4) * (S + y) + |B₀| := by nlinarith
  have w911673 : 3 * t / 4 * y ≤ S + |B₀| := by nlinarith [mul_nonneg ht.le hS]
  have h7 : e * y ≤ μ / 3 * (S + |B₀|) := by
    have : e * y = μ / 3 * (3 * t / 4 * y) := by rw [he]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left w911673 (by linarith)
  have w376869 : e ≤ μ / 4 := by rw [he]; nlinarith
  have w004267 : e * S ≤ μ / 4 * S := mul_le_mul_of_nonneg_right w376869 hS
  have w754179 : μ / 3 * |B₀| ≤ |B₀| := by nlinarith
  nlinarith

end w005522

theorem w005522 : w801446 := by
  intro w654329 hCB w686387 hDiv d m r w424745 hdm ε hε
  have w999239 : 3 ≤ d := by
    by_contra h
    have h' : d - 2 = 0 := by omega
    rw [h'] at hdm
    simp at hdm
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have w469865 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast w999239
    linarith
  have w944736 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (d : ℝ) < m * ((d : ℝ) - 2) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdm
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  set c : ℝ := (d : ℝ) / (m * ((d : ℝ) - 2)) with w215133
  have hc1 : c < 1 := by rw [w215133, div_lt_one (by positivity)]; exact hlt
  have hc0 : 0 ≤ c := by positivity
  set t : ℝ := 1 - c with w467053
  have ht : 0 < t := by linarith
  have w038255 : t ≤ 1 := by linarith
  set μ : ℝ := min ε 1 with w348278
  have hμ0 : 0 < μ := lt_min hε one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have w793505 : μ ≤ ε := min_le_left _ _
  set e : ℝ := μ * t / 4 with w878028
  have he : 0 < e := by positivity
  obtain ⟨B₀, hB₀⟩ := hDiv d r e he
  refine ⟨2 * |B₀|, ?_⟩
  intro F E _ _ _ _ _ hr f α hinj w428092
  have hD := hB₀ F E hr f α hinj w428092
  have hL := w686387 F E d m f α w999239 w424745 hinj w428092
  obtain ⟨hiso, -, hk⟩ := hCB E d α w999239 hinj
  have w532320 : 0 ≤ w161648 α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (w654329.1 F {w | ¬w354212 m f w} {w | ¬w354212 m f w}).1
  have w840653 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + ε) *
        (w563039 {w | ¬w354212 m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with w910356
    set S : ℝ := w563039 {w | ¬w354212 m f w} + Real.log |(NumberField.discr F : ℝ)|
      with w457018
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ w161648 α / m / n := by positivity
    have hx : w266979 α / n ≤ (1 + e) * (S + w161648 α / m / n) + B₀ := by
      have : w563039 {w | ¬w966096 f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + w161648 α / m / n := by rw [w457018]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + e)
      linarith
    have hyx : w161648 α / m / n ≤ c * (w266979 α / n) := by
      have h1 : w161648 α ≤ d * w266979 α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ w469865]; linarith
      have h2 : w161648 α / m / n ≤ d * w266979 α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 w944736.le) hn.le
      calc w161648 α / m / n ≤ d * w266979 α / ((d : ℝ) - 2) / m / n := h2
        _ = c * (w266979 α / n) := by
          rw [w215133]; field_simp
    have key := w005522.w228978 ht w038255 (by rw [w467053]; ring) w878028 hμ0 hμ1 hy hS
      hx hyx
    have hfin : (1 + 7 * μ / 12) * S ≤ (1 + ε) * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    rw [sub_div]
    linarith

end w439130.w705092.w897473
