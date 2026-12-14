module
public import P.M15260
public import P.M99787
public import P.M30933

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain Module Polynomial w351061

theorem w772274 : w021352 := by
  classical
  intro d A hA F _ _ hd S a b u v ha hb hu w573381 huv
  set w := a * u with hw
  have hw0 : w ≠ 0 := mul_ne_zero ha hu.1
  have hw1 : w - 1 = -(b * v) := by rw [hw]; linear_combination huv
  have w121965 : w ≠ 1 := by
    intro h
    have : -(b * v) = 0 := by rw [← hw1, h, sub_self]
    exact mul_ne_zero hb w573381.1 (neg_eq_zero.mp this)
  have w841299 {x : F} (hx : x ≠ 0) {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ w241348 x) :
      p.valuation F x = 1 := by
    by_contra h
    exact hp ((w172054 hx).mpr h)
  set T := S ∪ w241348 a ∪ w241348 b
  have hT : ∀ p ∉ T, p.valuation F w = 1 ∧ p.valuation F (w - 1) = 1 := by
    intro p hp
    simp only [T, Finset.mem_union, not_or] at hp
    obtain ⟨⟨hpS, hpa⟩, hpb⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [hw, map_mul, w841299 ha hpa, hu.2 p hpS, one_mul]
    · rw [hw1, Valuation.map_neg, map_mul, w841299 hb hpb, w573381.2 p hpS, one_mul]
  have w239852 : w647290 w ≤ w698540 S + 2 * ht a + 2 * ht b := by
    calc w647290 w ≤ w698540 T := w595074 T hT
      _ ≤ w698540 (S ∪ w241348 a) + w698540 (w241348 b) :=
          w079263 _ _
      _ ≤ w698540 S + w698540 (w241348 a) + w698540 (w241348 b) := by
          gcongr; exact w079263 _ _
      _ ≤ w698540 S + 2 * ht a + 2 * ht b := by
          gcongr
          · exact w790976 a
          · exact w790976 b
  have habc := hA F hd w hw0 w121965
  have hu_le : ht u ≤ ht w + ht a := by
    have : u = w / a := by rw [hw]; field_simp
    rw [this]; exact w879351 w a
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w455118 := w552000 a
  have w035723 := w552000 b
  have w753407 := w875128 S
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have w072413 := abs_nonneg A
  nlinarith [mul_nonneg w072413 w455118, mul_nonneg w072413 w035723, mul_nonneg w072413 w753407]

end w387988
