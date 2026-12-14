module
public import P.M52362

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial

def w384671 (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ i j, r < i + j → (G.coeff i).coeff j = 0

def w605086 (G : ℚ[X][X]) (A : ℝ) : Prop :=
  ∀ i j, ∃ c : ℤ, (G.coeff i).coeff j = c ∧ |(c : ℝ)| ≤ A

def w847993 (G : ℚ[X][X]) (r : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), ((G.coeff i).coeff (r - i) : ℝ) * u ^ (r - i) * v ^ i

def w907444 (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ u v : ℝ, (u, v) ≠ 0 → w847993 G r u v ≠ 0

def w856513 (G : ℚ[X][X]) (X : ℝ) : Set (ℤ × ℤ) :=
  {p | |(p.1 : ℝ)| ≤ X ∧ |(p.2 : ℝ)| ≤ X ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def w337788 (G : ℚ[X][X]) (a b : ℤ) (N : ℝ) : Set (ℤ × ℤ) :=
  {p | a ≤ p.1 ∧ ((p.1 - a : ℤ) : ℝ) ≤ N ∧ b ≤ p.2 ∧ ((p.2 - b : ℤ) : ℝ) ≤ N ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def w480661 (G : ℚ[X][X]) : Prop := Irreducible (G.map (mapRingHom (algebraMap ℚ ℂ)))

def w782387 (G : ℚ[X][X]) (g : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K),
    w387988.w897473.w887255 G t y ∧ w387988.w897473.w030724 ℚ K ∧ w387988.w897473.w236986 ℚ K = g

def shift (G : ℚ[X][X]) (a b : ℚ) : ℚ[X][X] := (G.map (compRingHom (X + C a))).comp (X + C (C b))

end w439130.w979832.w569116
