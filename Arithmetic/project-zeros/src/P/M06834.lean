module

public import P.M69642
public import P.M50779
public import P.M49581
public import P.M96835

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

def w320320 (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -c; 0, 1]

structure w831772 (A : v746865) (k : ℕ) where
  E : w494126 A k
  node : Fin k → ℤ
  inj : Function.Injective node
  w448376 : ∀ v, E.w858857 v = w320320 (node v)
  w669257 : ℕ
  w992836 : 1 ≤ w669257
  w282092 : ∀ v, E.R v = w669257
  two_le : 2 ≤ k

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def v749107 (a : ℕ) (w : Fin k) : ℤ × ℤ := ((a : ℤ) * F.node w + 1, a)

def u (a : ℕ) (w v : Fin k) : ℤ := (a : ℤ) * (F.node w - F.node v) + 1

def w313477 (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (F.node w))

def w237008 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (F.node w))

def w739387 (v : Fin k) : ℤ := (F.w313477 v).eval (F.node v)

def w156585 (v : Fin k) : ℝ := Real.log |(F.w739387 v : ℝ)|

def w415796 (v : Fin k) (ℓ : Nat.Primes) : ℝ := padicValInt ℓ (F.w739387 v) * Real.log ℓ

def S : A.M.Sub (Fin (2 * F.w669257) × Fin k) := v747052.Sub.v361912 fun v => w022620 (F.E.z v) F.w669257

def v139598 : Matrix (Fin (k * (2 * F.w669257))) (Fin (2 * F.w669257) × Fin k) ℤ :=
  Matrix.of fun n w957165 => ((Polynomial.X - Polynomial.C (F.node w957165.2)) ^ (w957165.1 : ℕ) * F.w313477 w957165.2 ^ (2 * F.w669257)).coeff n

def w931005 : ℝ :=
  (1 - 1 / (k : ℝ)) * ∑ v, w530770 (F.E.z v) (F.E.v565840.v892529 ((F.node v : ℚ), 1)) -
    (1 - 1 / (2 * k : ℝ)) * F.E.v565840.w545985 F.E.v565840 + 1 / 2 * ∑ v, w225675 (F.E.z v) ^ 2

def w846178 (v : Fin k) : A.M.F := (F.E.z v).v933416 F.w669257

end w831772

end w920300.w403676
