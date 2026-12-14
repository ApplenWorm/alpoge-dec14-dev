import P.M14858
import P.M44677

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w879851 : w923992 := by
  intro hA w817546 w057948 w378662 hC hP hD L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs w619423 e he b
  obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := (hA.mean L Ω t hb).w405995 C.N b
  obtain ⟨q, c, hq⟩ := w057948 L Ω F t hb hg C b (r + 1) (by have := hs.card; omega)
  obtain ⟨p0, hδ, ht, w373821⟩ := w817546 L Ω F t hb hg C w619423 b _ q c hq
  have hdr := w378662 L Ω F t hb hg C b _ q c hq
  have w557112 := hD L Ω F t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨w579870, w959680, -⟩ := hC L Ω t hb C.N b d₀ hs.w578634.1 hs.w578634.2 w hw hwu
  have w671926 : 0 ≤ ∑ j, w553964 (b.1 (c j)) := sum_nonneg fun j _ => (hq.size j).1
  have w354342 : ∀ x : Ω, x ≠ 0 → (b.1 x : ℝ) = Real.exp (-w553964 (b.1 x)) := fun x hx => by
    rw [w553964, neg_neg, Real.exp_log]
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, w299637] at hwu
    exact hu.ne hwu
  have key : ∀ (x : Ω) (s : ℝ), x ≠ 0 → w553964 (b.1 x) ≤ s → ∀ y (n : ℝ≥0), b.1 (x / d₀ w * y) ≤ n →
      (b.1 y : ℝ) ≤ Real.exp (v599583 C.N b + s) * n := fun x s hx hxs y n h => by
    have e1 : y = d₀ w / x * (x / d₀ w * y) := by field_simp
    rw [e1, map_mul, NNReal.coe_mul]
    refine mul_le_mul ?_ (by exact_mod_cast h) (by positivity) (by positivity)
    rw [map_div₀, NNReal.coe_div, w354342 _ w579870, w354342 _ hx, ← Real.exp_sub, w959680]
    exact Real.exp_le_exp.2 (by linarith)
  by_cases hG : C.w767388 b
  · rw [if_pos hG] at w557112
    refine ⟨p0 _ (by linarith), by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_pos hG] at this
    rw [add_sub_assoc]
    exact key 1 _ one_ne_zero (by rw [map_one, w094607]; linarith) _ _ this
  · rw [if_neg hG] at w557112
    obtain ⟨p1, h2⟩ := w373821 hG
    refine ⟨p1 _ w557112, by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_neg hG] at this
    rw [add_sub_assoc]
    exact key w _ hw0 (by linarith) _ _ this

end w439130.w902588.w526801
