module

public import P.M78254

@[expose] public section

namespace w387988

open WeierstrassCurve

private theorem w242846 (W : WeierstrassCurve ℂ) (X : ℂ) :
    w526547 W (X - W.b₂ / 12) = 4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216 := by
  simp only [w526547, c₄, c₆]
  ring

private theorem w065329 (W : WeierstrassCurve ℂ) (x y : ℂ) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = w526547 W x := by
  rw [Affine.equation_iff]
  simp only [w526547, b₂, b₄, b₆]
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

private theorem w829238 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) : w027482 L = W.Δ := by
  rw [w027482, hL.1, hL.2]
  linear_combination -W.c_relation / 1728

private theorem w312381 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 = w526547 W (w204964 W L z) := by
  rw [L.derivWeierstrassP_sq z hz, w204964, w242846, hL.1, hL.2]

private theorem w522580 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    2 * w342006 W L z + W.a₁ * w204964 W L z + W.a₃ = L.derivWeierstrassP z := by
  rw [w342006]
  ring

theorem w745491 : w692097 := by
  intro hF hH W L hL
  have hΔ : W.Δ ≠ 0 := w829238 hL ▸ (hH L).1
  refine ⟨fun z hz ↦ ?_, fun x y h ↦ ?_⟩
  · rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, w065329,
      w522580, w312381 hL hz]
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  have hx : w204964 W L z = x := by
    rw [w204964, hzx]
    ring
  have hsq : L.derivWeierstrassP z ^ 2 = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [w312381 hL hz, hx, (w065329 W x y).1 h]
  obtain hz' | hz' := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  · refine ⟨z, hz, hx, ?_⟩
    rw [w342006, hx, hz']
    ring
  · have hnx : w204964 W L (-z) = x := by rw [w204964, L.weierstrassP_neg, ← w204964, hx]
    refine ⟨-z, by rwa [neg_mem_iff], hnx, ?_⟩
    rw [w342006, hnx, L.derivWeierstrassP_neg, hz']
    ring

end w387988
