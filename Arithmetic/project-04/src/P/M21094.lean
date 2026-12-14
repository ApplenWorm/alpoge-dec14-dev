module
public import P.M50496

@[expose] public section

namespace w387988.w875162.w947916

open WeierstrassCurve

private lemma w941141 (g₂ g₃ : ℂ) :
    (w923474 (g₂ / 108) (g₃ / 216)).Δ = g₂ ^ 3 - 27 * g₃ ^ 2 := by
  simp only [w923474, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma w969772 (g₂ g₃ : ℂ) : (w923474 (g₂ / 108) (g₃ / 216)).b₂ = 0 := by
  simp [w923474, WeierstrassCurve.b₂]

private lemma w249361 (Λ : PeriodPair) :
    w266749 (w923474 (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
  · simp only [w923474, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring

private lemma w696660 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    (w923474 (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Equation (Λ.weierstrassP z)
      (Λ.derivWeierstrassP z / 2) := by
  rw [Affine.equation_iff]
  have h := Λ.derivWeierstrassP_sq z hz
  simp only [w923474]
  linear_combination h / 4

theorem w648168 : w242665 := by
  intro w467323 Λ z n hΔ hz hnz
  have w582633 : (w923474 (Λ.g₂ / 108) (Λ.g₃ / 216)).Δ ≠ 0 := by rw [w941141]; exact hΔ
  have heq := w696660 Λ hz
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero w582633).mp heq
  refine ⟨hns, ?_⟩
  obtain ⟨φ, -, w441061, hx⟩ := w467323 _ Λ (w249361 Λ)
  have hnφ : n • φ z = 0 := by
    rw [← map_nsmul, w441061, nsmul_eq_mul]
    exact hnz
  have hxz := hx z hz
  rw [w969772, zero_div, sub_zero] at hxz
  cases hφ : φ z with
  | zero => exact absurd ((w441061 z).1 hφ) hz
  | some x' y' h' =>
    rw [hφ] at hxz hnφ
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hxz
    subst hxz
    rcases Affine.Y_eq_of_X_eq heq h'.1 rfl with hy | hy
    · subst hy
      exact hnφ
    · have hP : (Affine.Point.some _ _ hns) = -Affine.Point.some _ _ h' := by
        simp only [Affine.Point.neg_some, hy]
      rw [hP, smul_neg, hnφ, neg_zero]

end w387988.w875162.w947916
