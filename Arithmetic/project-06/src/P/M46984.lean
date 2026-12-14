import P.M55593

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w900469
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem w073068 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    w837720 R (s * t) = w837720 R s * w837720 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem w009663 (A : v166225) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)).map (w837720 A.F t) =
      S.map (w837720 A.F t) ⊓ v747052.Sub.v663963 (w837720 A.F s) ⊥ := by
  rw [w073068, ← v747052.Sub.v915491, v747052.Sub.w394889]

end w900469

open w900469 in
theorem w699224 (w199037 : w848103) : w900469 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (w199037 A ℓ t S).2.2.2
  have hK : A.B.w199037 ℓ (S.map (w837720 A.F t)) ⊓ v747052.Sub.v663963 s ⊥ ⊓ (A.B.w199037 ℓ S).map t =
      (A.B.w199037 ℓ S ⊓ v747052.Sub.v663963 (s * t) ⊥).map t := by
    rw [← v747052.Sub.v915491, v747052.Sub.w394889, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.w546686 ℓ (s * t) S = A.B.w546686 ℓ s (S.map (w837720 A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.w199037 ℓ (S.map (w837720 A.F t))).map s) (((A.B.w199037 ℓ S).map t).map s) := by
    rw [w585747.w546686, w073068, ← v747052.Sub.v708928, ← v747052.Sub.v708928]
    exact (A.B.pl ℓ).T.rel_add (v747052.Sub.v146988 s hXY) (w199037 A ℓ s (S.map (w837720 A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.w865360 s hXY
  rw [← (A.B.pl ℓ).T.w961613 (_ ⊓ _), hK] at h₂
  have h₃ : A.B.w546686 ℓ t (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ (S.map (w837720 A.F t)) ⊓ v747052.Sub.v663963 s ⊥)
        ((A.B.w199037 ℓ S ⊓ v747052.Sub.v663963 (s * t) ⊥).map t) := by
    rw [w585747.w546686, w009663, (w199037 A ℓ s (S.map (w837720 A.F t))).2.2.1, (w199037 A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end w439130.w906888.v602443.w514021.v262492
