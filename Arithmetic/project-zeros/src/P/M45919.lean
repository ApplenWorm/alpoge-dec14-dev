module

public import P.M00675
public import P.M75980
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

variable {k : ℕ} (node : Fin k → ℤ)

def w607290 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (node w))

def w391006 (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (node w))

def w229600 (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun mv w828903 =>
    (Polynomial.taylor (node mv.2) (Polynomial.X ^ (w828903.2 : ℕ) * w607290 node ^ (w828903.1 : ℕ))).coeff mv.1

def v219170 (f : ℤ[X]) (j : ℕ) : ℤ[X] := (f /ₘ w607290 node ^ j) %ₘ w607290 node

def w497977 (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun w828903 mv =>
    (v219170 node ((Polynomial.X - Polynomial.C (node mv.2)) ^ (mv.1 : ℕ) * w391006 node mv.2 ^ (2 * b))
      w828903.1).coeff w828903.2

variable {A : v746865}

def w477984 {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) : A.M.Sub (Fin (2 * b) × Fin k) :=
  v747052.Sub.v361912 fun v => w904492.w264436 (U v)

def w239560 (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * b) × Fin k) :=
  v747052.Sub.v361912 fun v => w904492.w264436 fun m : Fin (2 * b) => (z v).step ((b : ℝ) - m)

def pull (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : A.M.Sub (Fin (2 * b) × Fin k) :=
  v747052.Sub.v663963 (w837720 ℚ (w229600 node b)) V

def w760293 (d : v622112 A) (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : ℝ :=
  d.deg V - d.deg (pull node b V)

end w978382

end w920300.w403676
