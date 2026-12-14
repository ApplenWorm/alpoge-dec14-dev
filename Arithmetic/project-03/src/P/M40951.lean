module
public import P.M00990
public import P.M26121

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Polynomial

def w127038 (N : ℕ) (c : Fin N → ℤ) : ℤ[X] :=
  X ^ N - ∑ i : Fin N, C (c i) * X ^ (Fin.rev i : ℕ)

def w038387 {R : Type*} [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s : ℕ → R) : Prop :=
  ∀ k, s (k + N) = ∑ i : Fin N, (c i : R) * s (k + (Fin.rev i : ℕ))

def w321188 {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def w091271 {K : Type*} [Field K] (R : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R

def w905459 (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def w558593 (N : ℕ) : ℕ := (w026530 N.factorial).factorial

def w620534 (N M : ℕ) : ℕ := N.factorial * (N ^ N * (M + 1) ^ N) ^ N

def w103718 (N M L R : ℕ) : ℕ := N ^ 2 * (M + 1) ^ L * (2 * L) ^ N * R

def w014511 (N M : ℕ) : ℕ :=
  w103718 N M (w558593 N) (w620534 N M)

def w650601 (A : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), A n N d

def w939136 (C : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), C n d

def w822122 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  w650601 A N * (1 + w558593 N * (M + 1) + N * w014511 N M +
    w939136 C N * (M + 2)) + w014511 N M + 1

def w315025 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  ∑ N' ∈ Finset.range (N + 1), w558593 N' * (w822122 A C N' M + 1) + N

def w692589 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  w315025 A C N M + w558593 N

end w439130.v447140.v804606
