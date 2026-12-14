module
public import P.M82164

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain

private theorem w217978 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y z : F} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : v.valuation F z ≤ v.valuation F y) : min (w698702 v x) (w698702 v y) ≤ w698702 v z := by
  have w463900 : (v.valuation F z).log ≤ (v.valuation F y).log :=
    (WithZero.log_le_log ((map_ne_zero _).mpr hz) ((map_ne_zero _).mpr hy)).2 h
  exact (min_le_right _ _).trans (by unfold w698702; exact neg_le_neg w463900)

theorem w293917 : w033907 := by
  intro F _ _ v x y hx hy hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hvx : v.valuation F x ≠ 0 := (map_ne_zero _).mpr hx
  have hvy : v.valuation F y ≠ 0 := (map_ne_zero _).mpr hy
  constructor
  · rcases le_total (v.valuation F x) (v.valuation F y) with h | h
    · exact w217978 v hy hd
        ((Valuation.map_sub _ x y).trans (max_eq_right h).le)
    · rw [min_comm]
      exact w217978 v hx hd
        ((Valuation.map_sub _ x y).trans (max_eq_left h).le)
  · intro w713276
    have hne' : v.valuation F x ≠ v.valuation F y := fun h => w713276 (by unfold w698702; rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · have w463900 := (WithZero.log_lt_log hvx hvy).2 h
      rw [min_eq_right (by unfold w698702; exact (neg_lt_neg w463900).le)]
      unfold w698702
      rw [Valuation.map_sub_eq_of_lt_right _ h]
    · have w463900 := (WithZero.log_lt_log hvy hvx).2 h
      rw [min_eq_left (by unfold w698702; exact (neg_lt_neg w463900).le)]
      unfold w698702
      rw [Valuation.map_sub_eq_of_lt_left _ h]

end w439130.w203918
