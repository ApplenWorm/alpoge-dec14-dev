module
public import Mathlib

@[expose] public section

namespace w439130.v447140.v804606

def w240287 (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def w449845 (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (w240287 N c)^[k] u0 ⟨0, h⟩ else 0

def w859300 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, w449845 N c u0 k = 0) → ∃ k ≤ B N M, w449845 N c u0 k = 0

def w012189 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ w859300 B

def w242764 (c u0 : List ℤ) (k : ℕ) : ℤ :=
  w449845 c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def w903774 : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, w242764 p.1 p.2 k = 0

def w328611 : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    w242764 p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ w072722 ∈ (Z p).2, w072722.1 ≤ k ∧ k % w072722.2 = w072722.1 % w072722.2

end w439130.v447140.v804606
