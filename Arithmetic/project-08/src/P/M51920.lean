module

public import P.M83332

@[expose] public section

namespace w387988

open NumberField WeierstrassCurve

open Classical in
theorem w262890 {L : Type} [Field L] [NumberField L] (hU : w778656)
    (hA : w113605) (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) (v : InfinitePlace L) (p : ℕ)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hpP : p • P = 0) :
    ∃ (Lp : PeriodPair) (z : ℂ), w266749 (W.map v.embedding) Lp ∧ z ∉ Lp.lattice ∧
      (p : ℂ) * z ∈ Lp.lattice ∧ v.embedding (P.xRep 0 + W.b₂ / 12) = Lp.weierstrassP z := by
  let _ : Algebra L ℂ := v.embedding.toAlgebra
  have w870431 : (W.map v.embedding).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  obtain ⟨Lp, hLp⟩ := hU _ w870431
  obtain ⟨φ, w398641, w157691, w827762⟩ := hA _ Lp hLp
  let ι : W.toAffine.Point →+ (W.map v.embedding).toAffine.Point :=
    Affine.Point.map (W' := W) (Algebra.ofId L ℂ)
  have hι : Function.Injective ι := Affine.Point.map_injective (W' := W) (Algebra.ofId L ℂ)
  obtain ⟨z, hz⟩ := w398641 (ι P)
  have w333658 : z ∉ Lp.lattice := by
    intro h
    apply hP
    apply hι
    rw [map_zero, ← hz]
    exact (w157691 z).mpr h
  refine ⟨Lp, z, hLp, w333658, ?_, ?_⟩
  · apply (w157691 _).mp
    rw [← nsmul_eq_mul, map_nsmul, hz, ← map_nsmul, hpP, map_zero]
  · have hx := w827762 z w333658
    rw [hz] at hx
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · have w479046 : (ι (Affine.Point.some x y h)).xRep 0 = v.embedding x := rfl
      rw [w479046, WeierstrassCurve.map_b₂] at hx
      rw [map_add, map_div₀, map_ofNat]
      change v.embedding x + _ = _
      rw [hx]
      ring

end w387988
