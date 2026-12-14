module
public import P.M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace w883580.Field.v640539
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w557385 : B.w199037 (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.w087250 (⊤ : M.Sub κ)
  exact v556251.v229830.v561332 h.1 v556251.w891229.1 h.1.2.1
    (le_of_eq (by rw [v556251.w891229.2, h.2, w322504.w038050, B.w136977, mul_one]))

theorem w422231 : B.w199037 (⊥ : M.Sub κ) = ⊥ := by
  have h := B.w087250 (⊥ : M.Sub κ)
  exact (v556251.v229830.v561332 v556251.w762388.1 h.1 bot_le
    (le_of_eq (by rw [h.2, w322504.w629957, v556251.w762388.2]))).symm

theorem w569206 (S S' : M.Sub κ) : B.w199037 (S ⊓ S') = B.w199037 S ⊓ B.w199037 S' := by
  classical
  have h := B.w373948 (1 : Matrix κ κ O) S S'
  simpa [toF, Matrix.map_one, v747052.Sub.w814341] using h

end w883580.Field.v640539
