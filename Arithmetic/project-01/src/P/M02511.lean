import P.M65233

namespace w595962

open Matrix

def w393395 (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def w102873 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (w393395 h) (w393395 h)

def w520561 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, w668437 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, w957564 Λ Ω ∧ ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop,
    w668437 (H n) P → ∃ Λ', P Λ' ∧ w489685 Λ' (v610481 (w102873 Ω))

end w595962
