module
public import P.M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace w883580.Field.v640539
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w560156 (s : Matrix μ κ O) (t : Matrix κ ι O) (S : B.T.Sub ι) : B.v847465 s (B.v847465 t S) = B.v847465 (s * t) S := by
  simp only [v847465, OrderIso.symm_apply_apply, v747052.Sub.v708928]

theorem v632489 [DecidableEq ι] (S : B.T.Sub ι) : B.v847465 (1 : Matrix ι ι O) S = S := by
  simp only [v847465, v747052.Sub.v117787, OrderIso.apply_symm_apply]

theorem w967652 (t : Matrix κ ι O) : GaloisConnection (B.v847465 t) (B.w073250 t) := by
  intro S S'
  simp only [v847465, w073250]
  rw [← OrderIso.le_symm_apply]
  exact (v747052.Sub.v144200 t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem w035592 (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.v847465 (t + t') S ≤ B.v847465 t S ⊔ B.v847465 t' S := by
  simp only [v847465]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [v747052.Sub.v186788, v747052.Sub.v836936, v747052.Sub.v279948, v747052.Sub.v279948, v747052.Sub.v279948, w515163]
  exact Submodule.map_add_le _ _ _

end w883580.Field.v640539
