module

public import P.M06834
public import P.M47837

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

section w206673

variable {K : Type} [Field K] {M : w322504.{0} K}

def w897269 (w669257 b : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * w669257 / b)).image (· * b)

def w408787 (g : Matrix (Fin 2) (Fin 2) K) (w669257 b : ℕ) (B : ℕ → w657597 M) : M.Sub (Fin (2 * w669257)) :=
  ⨆ i ∈ w897269 w669257 b, ((B i).w324956 g i).map (w165934 ((Polynomial.X : K[X]) ^ (2 * w669257 - i)) i (2 * w669257))

def w473527 (g : Matrix (Fin 2) (Fin 2) K) (w669257 b : ℕ) (B : ℕ → w657597 M) (z : M.F) : ℝ :=
  w322504.w553964 (w408787 g w669257 b B) - w322504.w553964 (w408787 g w669257 b B ⊓ w022620 z w669257)

def w243430 (w669257 b : ℕ) (B : ℕ → w657597 M) : ℝ :=
  ∑ i ∈ w897269 w669257 b, (B i).v857391 * (2 * (i : ℝ) * b - (b : ℝ) ^ 2)

end w206673

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w758987 (b : ℕ) (B : ℕ → w657597 A.M) (v : Fin k) : A.M.Sub (Fin (2 * F.w669257)) := w408787 (F.E.g v) F.w669257 b B

def w255194 (b : ℕ) (B : ℕ → w657597 A.M) : A.M.Sub (Fin (2 * F.w669257) × Fin k) := v747052.Sub.v361912 (F.w758987 b B)

def delta (b : ℕ) (B : ℕ → w657597 A.M) (v : Fin k) : ℝ := w473527 (F.E.g v) F.w669257 b B (F.E.z v)

def w869371 (ℓ : Nat.Primes) (v : Fin k) : ℝ := 2 * (2 * F.w669257 : ℕ) * padicValInt ℓ (F.w739387 v)

def w274405 (b e : ℕ) : Matrix (Fin b × Fin k) (Fin e) ℤ :=
  Matrix.of fun w957165 n => ((n : ℕ).choose (w957165.1 : ℕ) : ℤ) * F.node w957165.2 ^ ((n : ℕ) - w957165.1)

end w831772

end w920300.w403676
