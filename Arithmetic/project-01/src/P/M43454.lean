module
public import P.M22568

@[expose] public section

namespace w387988

open w351061 Real

private lemma w663171 {x : ℝ} (hx : 0 ≤ x) (e : ℝ) :
    (x ^ (e / 6)) ^ 6 = x ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

private lemma w918290 {A r : ℝ} (ε : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) :
    ((8 * A) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * r ^ (1 + ε)) ^ 6 =
      8 * A * (4 * r) ^ (6 + 6 * ε) := by
  have w376869 : ((8 * A) ^ (1 / 6 : ℝ)) ^ 6 = 8 * A := by
    rw [w663171 (by positivity) 1, Real.rpow_one]
  have h4 : ((4 : ℝ) ^ (1 + ε)) ^ 6 = 4 ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, w663171 (by norm_num)]
  have w714222 : (r ^ (1 + ε)) ^ 6 = r ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, w663171 hr]
  rw [mul_pow, mul_pow, w376869, h4, w714222, Real.mul_rpow (by norm_num) hr]
  ring

theorem w892985 : w078550 := by
  intro w052138 w712974 ε hε
  obtain ⟨C, hC⟩ := w712974 (6 * ε) (by positivity)
  refine ⟨(8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε), ?_⟩
  intro a b c ha hb hab habc
  obtain ⟨W, hΔ, w159613, hc₄, hN⟩ := w052138 a b c ha hb hab habc
  have hS := hC W hΔ w159613
  have hr : (0 : ℝ) ≤ (w856042 (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hc : (c : ℝ) ^ 6 ≤ 8 * |(W.c₄ : ℝ)| ^ 3 := by
    have h2 : (c : ℝ) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast hc₄
    calc (c : ℝ) ^ 6 = ((c : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      _ = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
  have w301502 : |(W.c₄ : ℝ)| ^ 3 ≤ C * (w445573 W : ℝ) ^ (6 + 6 * ε) := by
    refine le_trans ?_ hS
    have hmax : |W.c₄| ^ 3 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast hmax
  have hN' : (w445573 W : ℝ) ≤ 4 * (w856042 (a * b * c) : ℝ) := by exact_mod_cast hN
  have w226095 : C * (w445573 W : ℝ) ^ (6 + 6 * ε) ≤
      |C| * (4 * (w856042 (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
    calc C * (w445573 W : ℝ) ^ (6 + 6 * ε)
        ≤ |C| * (w445573 W : ℝ) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (4 * (w856042 (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hN' (by positivity)) (abs_nonneg C)
  have w911673 : (c : ℝ) ^ 6 ≤
      ((8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * (w856042 (a * b * c) : ℝ) ^ (1 + ε)) ^ 6 := by
    rw [w918290 ε (abs_nonneg C) hr]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 w911673

end w387988

