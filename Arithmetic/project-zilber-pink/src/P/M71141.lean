module
public import P.M03944
public import P.M51352

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w845453
open w357961

theorem w637288 {A : v746865} {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {t : Matrix ι ι ℤ} (ht : (w837720 ℚ t).det ≠ 0) {X Y : A.M.Sub ι} (hXY : X ≤ Y)
    (hX : v746865.w373349 t X = X) (hY : v746865.w373349 t Y = Y) : A.w546686 ℓ t X ≤ A.w546686 ℓ t Y := by
  have hu : IsUnit (w837720 ℚ t).det := isUnit_iff_ne_zero.mpr ht
  have h1 : w837720 ℚ t * (w837720 ℚ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (w837720 ℚ t)⁻¹ * w837720 ℚ t = 1 := Matrix.nonsing_inv_mul _ hu
  have hX' : X.map (w837720 ℚ t) = X := hX
  have hY' : Y.map (w837720 ℚ t) = Y := hY
  have hc : X.v663963 (w837720 ℚ t) = X := by
    have e : X.map (w837720 ℚ t) = X.v663963 (w837720 ℚ t)⁻¹ := v747052.Sub.w922803 h1 h2 X
    calc X.v663963 (w837720 ℚ t) = (X.v663963 (w837720 ℚ t)⁻¹).v663963 (w837720 ℚ t) := by rw [← e, hX']
      _ = X.v663963 ((w837720 ℚ t)⁻¹ * w837720 ℚ t) := v747052.Sub.v915491 _ _ _
      _ = X := by rw [h2, v747052.Sub.w814341]
  have hb : A.w199037 ℓ X = A.w199037 ℓ Y ⊓ (A.w199037 ℓ X).v663963 t := by
    have h := A.w373948 ℓ t Y X
    rwa [hc, inf_eq_right.mpr hXY] at h
  have hm : (A.w199037 ℓ X).map t = (A.w199037 ℓ Y).map t ⊓ A.w199037 ℓ X := by
    conv_lhs => rw [hb]
    exact v747052.Sub.w394889 _ _ _
  unfold v746865.w546686
  rw [hX', hY', hm]
  calc (A.pl ℓ).T.rel (A.w199037 ℓ X) ((A.w199037 ℓ Y).map t ⊓ A.w199037 ℓ X)
      = (A.pl ℓ).T.rel (A.w199037 ℓ X) ((A.w199037 ℓ Y).map t) :=
        w289466.v518576 _ (by rw [inf_comm _ (A.w199037 ℓ X), ← inf_assoc, inf_idem])
    _ ≤ (A.pl ℓ).T.rel (A.w199037 ℓ Y) ((A.w199037 ℓ Y).map t) :=
        w289466.w473026 _ ((A.w199037 ℓ).mono hXY) _

end w883580.Field.w845453
