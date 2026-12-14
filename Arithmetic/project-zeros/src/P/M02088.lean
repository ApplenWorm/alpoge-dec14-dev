module
public import P.M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace w883580.Field.v640539
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w373961 (t : Matrix κ ι ℤ) (S : B.T.Sub ι) : B.v847465 (tov129527 t) S = S.map t := by
  rw [v847465, B.iso_map, OrderIso.apply_symm_apply]

theorem w757520 (t : Matrix κ ι O) (A : B.T.Sub ι) (C : B.T.Sub κ) :
    B.T.rel (B.v847465 t A ⊔ C) C = B.T.rel A (B.w073250 t C) := by
  have h1 : B.v847465 t A ⊔ C = B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) := by
    rw [OrderIso.map_sup, OrderIso.apply_symm_apply]; rfl
  calc B.T.rel (B.v847465 t A ⊔ C) C
      = B.T.rel (B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C)) (B.iso κ ((B.iso κ).symm C)) := by
        rw [h1, OrderIso.apply_symm_apply]
    _ = B.w874907.rel (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) ((B.iso κ).symm C) := B.w041358 _ _
    _ = B.w874907.rel ((B.iso ι).symm A) (((B.iso κ).symm C).v663963 t) := B.w874907.rel_map _ _ _
    _ = B.T.rel A (B.w073250 t C) := by
        rw [← B.w041358, OrderIso.apply_symm_apply]; rfl

end w883580.Field.v640539
