module

public import P.M62985

@[expose] public section

noncomputable section

namespace w920300.w403676.w364719

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

def w785500 (c : ℤ) (b e : ℕ) : Matrix (Fin b) (Fin e) ℤ :=
  Matrix.of fun j n => ((n : ℕ).choose (j : ℕ) : ℤ) * c ^ ((n : ℕ) - j)

def low (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if p.2 < m then 1 else 0

def w128794 (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix ι (ι × Fin k) ℤ :=
  w996693 ℤ fun j : ι => (j, m)

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w697477 (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ b

def w662763 (b i : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ (if w < m then i - b else i)

def w398590 (i : ℕ) (v : Fin k) : ℤ[X] := ((F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i

def w871843 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b : ℕ) (v : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  A.w199037 ℓ (𝔟.w324956 (F.E.g v) b)

def w996485 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  v747052.Sub.v361912 fun v => (w871843 F ℓ 𝔟 b v).map (w165934 (w398590 F i v) b b)

def w054699 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b e : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  (A.w199037 ℓ (𝔟.b e)).map (F.w274405 b e)

def w817146 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b e : ℕ) (m : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  (A.w199037 ℓ (𝔟.b e)).map (w785500 (F.node m) b e)

end w920300.w403676.w364719
