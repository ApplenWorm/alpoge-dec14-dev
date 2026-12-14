module
public import P.M94702

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w752128 {L : Type} [Field L] [NumberField L] (x : L) :
    {v : HeightOneSpectrum (𝓞 L) | w698702 v x ≠ 0}.Finite := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · convert Set.finite_empty
    ext v
    simp [w698702]
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v w573381
  simp only [Set.mem_ofPred_eq] at w573381
  have h1 : v.valuation L x ≠ 1 := by
    intro h
    apply w573381
    simp [w698702, h]
  have h0 : v.valuation L x ≠ 0 := by simpa using hx
  rcases lt_or_gt_of_ne h1 with h | h
  · right
    change 1 < v.valuation L x⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · left
    exact h

end w387988
