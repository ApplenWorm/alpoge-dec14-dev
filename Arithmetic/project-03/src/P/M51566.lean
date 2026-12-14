module
public import P.M19796

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

def w298279 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (K : Type) [Field K]
    (f : MvPolynomial ι K),
    (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
      aeval x V.Δ ≠ 0 → aeval x f = 0) →
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))

def w700895 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (G : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ),
    ∃ T p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p]
      (f : MvPolynomial ι K),
      (∃ s : ℕ, map (Int.castRingHom K) Δ ^ s * f ∈
        Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i))) →
      map (Int.castRingHom K) Δ ^ T * f ∈
        Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i))

def w842663 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (G : κ → MvPolynomial ι ℤ), ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i)

def w938128 : Prop :=
  w298279 → w700895 → w842663 →
    w207120

end w439130.w611278
