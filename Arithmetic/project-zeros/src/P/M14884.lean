module

public import P.M45919

@[expose] public section

noncomputable section

namespace w920300.w403676.w978382.w490973

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676 w920300.w403676.w978382

variable {k : ℕ} (node : Fin k → ℤ)

def w714982 (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := finProdFinEquiv

def w279570 (R : ℕ) : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℤ :=
  Matrix.of fun n w828903 => (Polynomial.X ^ (w828903.2 : ℕ) * w607290 node ^ (w828903.1 : ℕ)).coeff n

def w786356 (c : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  Matrix.of fun m n => c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ)


end w920300.w403676.w978382.w490973
