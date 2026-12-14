import P.M83051

namespace w439130.w902588

open scoped Classical

private theorem w777725 {k F : Type} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    Ideal.span {(⟨x, Algebra.subset_adjoin rfl⟩ : (Algebra.adjoin k {x}).toSubring)} ≠ ⊤ := by
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.mp h
  have hy' : y ∈ Algebra.adjoin k {x} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  have w107972 : x * Polynomial.aeval x p = 1 := congrArg Subtype.val hxy
  have w579418 : Polynomial.aeval x (Polynomial.X * p - 1) = 0 := by
    simp [w107972]
  have hp := (transcendental_iff.mp hx) _ w579418
  have hc := congrArg (fun q => Polynomial.coeff q 0) hp
  simp at hc

theorem w640886 : w232000 := by
  intro _ w548623 _ w971597 k F _ _ _ _ x hx
  have w592256 := (w548623 k F x hx).1
  have hx0 : x ≠ 0 := by simpa using hx 0
  obtain ⟨V, w030833, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _
    (w777725 w592256)
  have hxV : x ∈ V.nonunits := hV ⟨_, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hxV
  have w940419 : x ∈ V := (V.valuation_le_one_iff x).mp hxV.le
  have w852013 : x⁻¹ ∉ V := by
    intro h
    have h1 := (V.valuation_le_one_iff x⁻¹).mpr h
    rw [map_inv₀] at h1
    have hpos : 0 < V.valuation x := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
      exact hx0
    exact absurd hxV (not_lt.mpr ((inv_le_one₀ hpos).mp h1))
  let P : w877358 k F :=
    { R := V
      w329091 := fun c => w030833 (Subalgebra.algebraMap_mem (Algebra.adjoin k {x}) c)
      ne_top := fun h => w852013 (h ▸ ValuationSubring.mem_top _) }
  refine ⟨P, ?_⟩
  have w472461 : P.v121985 x = (P.w600707 x : ℤ) := by
    simp only [w877358.v121985]
    exact ite_eq_left_iff.mpr fun h => absurd w940419 h
  rw [w472461, Nat.cast_pos, Nat.pos_iff_ne_zero]
  intro hn
  apply w852013
  have w112245 : P.v494659 0 x⁻¹ := by
    right
    have : P.v121985 x⁻¹ = -(P.w600707 x⁻¹⁻¹ : ℤ) := by
      simp only [w877358.v121985]
      exact ite_eq_right_iff.mpr fun h => absurd h w852013
    rw [this, inv_inv, hn]
    simp
  exact (w971597 k F P x⁻¹).mpr w112245

end w439130.w902588
