import P.M26794

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704
open scoped Classical

namespace w406770

def w822589 (v : AbsoluteValue w687479 ℝ) (w573381 : IsNonarchimedean v) (s : ℝ) (hs : 0 < s) :
    AbsoluteValue w687479 ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (v.nonneg x) (v.nonneg y)
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  add_le' x y := by
    have h1 : v (x + y) ^ s ≤ (max (v x) (v y)) ^ s :=
      Real.rpow_le_rpow (v.nonneg _) (w573381 x y) hs.le
    have h2 : (max (v x) (v y)) ^ s ≤ v x ^ s + v y ^ s := by
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg (v.nonneg x) s]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg (v.nonneg y) s]
    exact h1.trans h2

theorem w088011 (v : AbsoluteValue w687479 ℝ) (w573381 : IsNonarchimedean v) (s : ℝ) (hs : 0 < s)
    (x : w687479) : w822589 v w573381 s hs x = v x ^ s := rfl

end w406770

theorem w406770 : w738993 := by
  intro F _ _ _ v l hA
  obtain ⟨w573381, t, ht, w013595⟩ := hA
  refine ⟨w406770.w822589 v w573381 t⁻¹ (inv_pos.mpr ht), fun a => ?_, fun a => ?_⟩
  · rw [w406770.w088011, w013595 a]
    exact Real.rpow_rpow_inv (AbsoluteValue.nonneg _ a) ht.ne'
  · rw [w406770.w088011]
    conv_lhs => rw [← Real.one_rpow t⁻¹]
    exact Real.rpow_le_rpow_iff (v.nonneg a) zero_le_one (inv_pos.mpr ht)

end w439130.w893729.v010040
