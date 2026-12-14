module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w985668 : w474073 := by
  intro p _ Φ
  have hu : ∀ i : Fin 2, WittVector.constantCoeff (w317477 p w184290 (w646443 p) i) = X (w321856 i 0) := fun i => by
    show (w317477 p w184290 (w646443 p) i).coeff 0 = _
    simp [w317477, WittVector.coeff_mk, w321856]
  show WittVector.constantCoeff (aeval (w317477 p w184290 (w646443 p)) Φ) = lo p (w454857 p Φ)
  induction Φ using MvPolynomial.induction_on with
  | C n => simp [lo, w454857]
  | add f g hf hg => simp only [map_add, w454857] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, w454857, aeval_X, hu] at hf ⊢
    rw [hf]
    simp [lo]

end w439130.v447140.w851393
