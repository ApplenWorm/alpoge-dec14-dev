import P.M33068

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

namespace w848103

variable (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w557385 : A.B.w199037 ℓ (⊤ : A.M.Sub ι) = (A.v132842 ℓ).T.o.pow ι :=
  w257410.w465640 (A.B.w087250 ℓ ⊤).1 w257410.w891229 (A.B.w087250 ℓ ⊤).1.2.1 (by
    rw [(A.B.w087250 ℓ ⊤).2, w257410.w846521, w322504.w038050, A.v296260, mul_one])

theorem w422231 : A.B.w199037 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (w257410.w465640 w257410.w762388 (A.B.w087250 ℓ ⊥).1 bot_le
    (by rw [(A.B.w087250 ℓ ⊥).2, w257410.w725224, w322504.w629957])).symm

theorem w178566 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.w199037 ℓ (S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) =
        A.B.w199037 ℓ S ⊓ v747052.Sub.v663963 t ⊥ := by
  rw [A.B.w373948, w422231]

omit [Fintype ι] [Fintype κ] in
theorem w981968 (t : Matrix κ ι ℤ) : v341367 (w837720 (𝓞 A.F) t) = w837720 A.F t := by
  ext k i
  simp [v341367, w837720]

theorem w348801 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.w199037 ℓ S).map t ≤ A.B.w199037 ℓ (S.map (w837720 A.F t)) :=
  calc (A.B.w199037 ℓ S).map t = A.B.op ℓ (w837720 (𝓞 A.F) t) (A.B.w199037 ℓ S) := (A.B.w687794 ℓ t _).symm
    _ ≤ A.B.w199037 ℓ (S.map (v341367 (w837720 (𝓞 A.F) t))) := A.B.w432884 ℓ _ S
    _ = A.B.w199037 ℓ (S.map (w837720 A.F t)) := by rw [w981968]

end w848103

theorem w289298 : w848103 := fun A ℓ _ _ _ _ t S =>
  ⟨w848103.w557385 A ℓ, w848103.w422231 A ℓ, w848103.w178566 A ℓ t S,
      w848103.w348801 A ℓ t S⟩

end w439130.w906888.v602443.w514021.v262492
