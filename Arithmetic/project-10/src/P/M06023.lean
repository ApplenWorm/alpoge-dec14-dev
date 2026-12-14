module

public import P.M46548

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma w812915 {a b : ℤ_[p]} (h : b ∣ a) : ‖a‖ ≤ ‖b‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

private lemma w544873 (hW : w334407 W) :
    w689465 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) := by
  obtain ⟨h₂, h₄, h₆, hp, h₈⟩ := hW
  simp only [w689465, baseChange, map_b₂, map_b₄, map_b₆, map_b₈]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (PadicInt.isUnit_iff.mp h₂ :)
  · exact w812915 h₄
  · exact w812915 h₆
  · exact (PadicInt.norm_lt_one_iff_dvd _).mpr hp
  · exact fun h => h₈ (PadicInt.coe_eq_zero.mp h)

private lemma w129521 (R : (W.baseChange ℚ_[p]).toAffine.Point) :
    w824528 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R =
      max (min ‖R.xRep 0‖ 1) √‖W.b₈‖ := by
  simp [w824528, baseChange, map_b₈]

private lemma w090314 (w523213 : w477561)
    (hW : w334407 W) {R : (W.baseChange ℚ_[p]).toAffine.Point}
    (hR : w824528 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R = 1) :
    R ∈ w311478 W := by
  rcases R with _ | ⟨x, y, h⟩
  · exact w863802 W
  rw [w156266 W h]
  intro hxy
  have hx := w523213 p W x y hW h.1 hxy
  have hb : √‖W.b₈‖ < 1 :=
    (Real.sqrt_lt' one_pos).mpr <|
      by simpa using (PadicInt.norm_lt_one_iff_dvd _).mpr hW.2.2.2.1
  rw [w129521] at hR
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hR
  exact (max_lt ((min_le_left _ _).trans_lt hx) hb).ne hR

open Classical in
theorem w274924 : w493824 := by
  intro w451795 w523213 p _ W P Q hW
  set v := NormedField.toAbsoluteValue ℚ_[p]
  have w573381 : IsNonarchimedean v := IsUltrametricDist.norm_add_le_max
  have hl := w451795 ℚ_[p] v _ w573381 (w544873 hW) P Q _ _ rfl rfl
  have h₈ : 0 < ‖W.b₈‖ := norm_pos_iff.mpr hW.2.2.2.2
  have hr : 0 < √‖W.b₈‖ := Real.sqrt_pos.mpr h₈
  have hpos (R : (W.baseChange ℚ_[p]).toAffine.Point) : 0 < w824528 v _ R :=
    hr.trans_le ((le_max_right _ _).trans_eq (w129521 R).symm)
  have w660186 (R : (W.baseChange ℚ_[p]).toAffine.Point) (hR : ‖R.xRep 0‖ ^ 2 ≤ ‖W.b₈‖) :
      w824528 v _ R = √‖W.b₈‖ := by
    rw [w129521]
    exact max_eq_right ((min_le_left _ _).trans (Real.le_sqrt_of_sq_le hR))
  refine ⟨fun hPQ => ?_, fun hP hQ => ?_⟩
  · have hst : w824528 v _ P = w824528 v _ Q := by
      rw [w129521, w129521, hPQ]
    have h1 : (1 : ℝ) ∈ ({w824528 v _ (P + Q), w824528 v _ (P - Q)} : Multiset ℝ) := by
      rw [hl, hst, min_self, max_self, div_self (hpos Q).ne']
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact .inr (w090314 w523213 hW h1.symm)
    · exact .inl (w090314 w523213 hW h1.symm)
  · have hb : v (W.baseChange ℚ_[p]).b₈ = ‖W.b₈‖ := by simp [v, baseChange, map_b₈]
    rw [w660186 P hP, w660186 Q hQ, hb, min_self, max_self, div_self hr.ne', Real.mul_self_sqrt h₈.le,
      div_self h₈.ne', max_eq_right (PadicInt.norm_le_one _)] at hl
    have h1 : w824528 v _ (P - Q) ∈ ({1, 1} : Multiset  ℝ) := by
      rw [← hl]
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1
    exact w090314 w523213 hW                            h1

end w387988
