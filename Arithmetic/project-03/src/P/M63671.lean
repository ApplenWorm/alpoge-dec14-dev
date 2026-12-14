import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open Matrix

private theorem w420416 {m N s : ℕ} (e₀ : Matrix (Fin m) (Fin m) ℚ) (U : Matrix (Fin m) (Fin N) ℚ)
    (I : Fin s → Fin m) (i : Fin s) : (e₀.submatrix I id * U) i = (e₀ * U) (I i) :=
  rfl

theorem w098733 : w939605 := by
  intro w969528 F _ _ 𝒢 ι m N n M Λ ξ f u y U e₀ hM w238217 hy w393730 w100873 s I
  exact w969528 F 𝒢 ι (Fin N) (Fin m) n M s Λ ξ f u y U (e₀.submatrix I id) hM w238217 hy w393730
    (fun w i => by rw [w420416]; exact w100873 w (I i))

end w439130.V.w121505.w416015.w139989
