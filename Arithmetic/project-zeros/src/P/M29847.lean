module

public import P.M06834
public import P.M97225

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def v111767 (c : Fin k) (n : ℕ) : Fin k :=
  ⟨(n + c) % k, Nat.mod_lt _ (by have := F.two_le; omega)⟩

def v388986 (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.w669257))) (Fin (2 * F.w669257) × Fin k) ℚ :=
  Matrix.of fun n w957165 => (-1 : ℚ) ^ ((n : ℕ) / k) * ((2 * F.w669257 - w957165.1 + ((n : ℕ) / k) - 1).choose (((n : ℕ) / k)) : ℚ) *
    (F.u a (F.v111767 c n) w957165.2 : ℚ) ^ (-((2 * F.w669257 - w957165.1 + ((n : ℕ) / k) : ℕ) : ℤ))

def w338451 (a : ℕ) (c : Fin k) (n : ℕ) : Matrix (Fin (k * (2 * F.w669257))) (Fin (2 * F.w669257) × Fin k) ℚ :=
  Matrix.of fun m w957165 => if (m : ℕ) < n then F.v388986 a c m w957165 else 0

def w320826 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.w669257))) : Matrix Unit (Fin (2 * F.w669257) × Fin k) ℚ :=
  Matrix.of fun _ w957165 => F.v388986 a c n w957165

def w116281 (a : ℕ) (c : Fin k) (n : ℕ) : A.M.Sub (Fin (2 * F.w669257) × Fin k) :=
  F.S ⊓ v747052.Sub.v663963 (F.w338451 a c n) ⊥

def w900565 (a : ℕ) (c : Fin k) (m : ℕ) : ℚ[X] :=
  Polynomial.C (a : ℚ) * Polynomial.X - Polynomial.C ((a : ℚ) * F.node (F.v111767 c m) + 1)

def v593690 (a : ℕ) : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (2 * F.w669257) × Fin k) ℚ :=
  diagonal fun w957165 => (a : ℚ) ^ (-((2 * F.w669257 - w957165.1 : ℕ) : ℤ))

def w982502 (a : ℕ) (w : Fin k) : ℚ × ℚ := (((F.v749107 a w).1 : ℚ), ((F.v749107 a w).2 : ℚ))

end w831772

end w920300.w403676
