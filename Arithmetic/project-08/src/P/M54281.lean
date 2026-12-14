module
public import P.M31420

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix
open scoped MatrixGroups

def w595700 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ w808351 J, ∀ g' ∈ w808351 J, g 0 0 = g' 0 0 → g 1 0 = g' 1 0 → g = g'

def w213136 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    J 1 0 ≠ 0 → ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ((w808351 J).filter fun g => a * g 0 0 + b = c * g 1 0).card ≤ 4

def w701901 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ ν : ZMod p → Fin 3 → ZMod p,
    (∀ t, ν t ≠ 0 ∧ ν t ⬝ᵥ ν t = 0) ∧ ∀ t t' (a : ZMod p), t ≠ t' → ν t' ≠ a • ν t

def w136342 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ u₁ w188269 u₃ : Fin 3 → ZMod p, u₁ ⬝ᵥ u₁ = 0 → w188269 ⬝ᵥ w188269 = 0 →
    u₃ ⬝ᵥ u₃ = 0 → (∀ a : ZMod p, w188269 ≠ a • u₁) → (∀ a : ZMod p, u₃ ≠ a • u₁) →
      (∀ a : ZMod p, u₃ ≠ a • w188269) → ∀ a b : ZMod p, u₃ ≠ a • u₁ + b • w188269

def w781596 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 10 ^ 4 ≤ p → ∀ V : Finset (Fin 3 → ZMod p), V.card ≤ 36 →
    ∃ ν ν' : Fin 3 → ZMod p, ν ≠ 0 ∧ ν ⬝ᵥ ν = 0 ∧ ν ⬝ᵥ ν' = 0 ∧ ν' ⬝ᵥ ν' ≠ 0 ∧
      (∀ w : Fin 3 → ZMod p, w ⬝ᵥ ν = 0 → w ⬝ᵥ ν' = 0 → ∃ l : ZMod p, w = l • ν) ∧
      ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, ν ≠ a • v + b • v'

def w290414 : Prop := w701901 → w136342 → w781596

def w302291 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ w808351 J, ∀ g' ∈ w808351 J, ∀ v v' : Fin 3 → ZMod p, v ⬝ᵥ v ≠ 0 →
      v' ⬝ᵥ v' = v ⬝ᵥ v → g 1 0 ≠ 0 → g' 1 0 ≠ 0 → g 0 0 / g 1 0 = g' 0 0 / g' 1 0 →
        (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' → (g' = g ∧ v' = v) ∨ (g' = -g ∧ v' = -v)

def w007565 : Prop := w595700 → w302291

def w966693 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (ι : Type) (S : Finset ι)
    (f a b : ι → ZMod p) (c : ι → K) (R : ℕ), ψ ≠ 1 → (R + 1) ^ 2 ^ R < p →
    (∀ i ∈ S, ∀ j ∈ S, f i = f j → a i = a j → b i = b j → i = j) →
    (∀ z : ZMod p, (S.filter fun i => f i = z).card ≤ R) →
    (∀ s t : ZMod p, ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) = 0) → ∀ i ∈ S, c i = 0

def w201438 : Prop := w026628 → w966693

def w553679 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → w336002 ≤ p →
    J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → s ⊆ w808351 J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def w034222 : Prop :=
  w213136 → w781596 → w302291 → w966693 → w553679

end w439130.v262029.v131027
