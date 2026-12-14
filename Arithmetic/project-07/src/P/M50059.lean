module
public import P.M82164

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain

theorem w633397 : w458836 := by
  intro F _ _ v x y hx hy
  unfold w698702
  rw [map_mul, WithZero.log_mul ((v.valuation F).ne_zero_iff.mpr hx)
    ((v.valuation F).ne_zero_iff.mpr hy), neg_add]

end w439130.w203918
