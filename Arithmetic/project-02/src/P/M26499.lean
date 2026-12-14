import P.M55593

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

namespace w627754

theorem w737063 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    w837720 R (t - t') = w837720 R t - w837720 R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem w268882 (w199037 : w848103) (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ v747052.Sub.v663963 (w837720 A.F t - w837720 A.F t') (⊥ : A.M.Sub κ)) :
    A.B.w199037 ℓ S ≤ v747052.Sub.v663963 (t - t') ⊥ := by
  rw [← w737063] at h
  have w441061 := (w199037 A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at w441061
  rw [w441061]
  exact inf_le_right

end w627754

theorem w448521 (w199037 : w848103) : w627754 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [w585747.w546686, w585747.w546686, w748890.v094646 h,
    w748890.v094646 (w627754.w268882 w199037 A ℓ h)]

end w439130.w906888.v602443.w514021.v262492
