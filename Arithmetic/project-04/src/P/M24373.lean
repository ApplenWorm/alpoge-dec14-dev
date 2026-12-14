module
public import P.M10717

@[expose] public section

namespace w387988.w875162.w287950

open w351061 Real Module Matrix Complex
open scoped Classical

def w984954 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 * ((z - ω) ^ 4)⁻¹) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def w622249 : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') →
      ∑' ω : Λ'.lattice, ((z - ω) ^ 4)⁻¹ =
        ∑ k ∈ Finset.range p, ∑' ω : Λ.lattice, ((z - k * t - ω) ^ 4)⁻¹

def w756115 : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') → z ∉ Λ'.lattice →
      6 * Λ'.weierstrassP z ^ 2 - Λ'.g₂ / 2 =
        ∑ k ∈ Finset.range p, (6 * Λ.weierstrassP (z - k * t) ^ 2 - Λ.g₂ / 2)

def w106238 : Prop := w984954 → w622249 → w756115

def w855434 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) (w366876 ν₁ α β : ℤ), p.Prime → w366876 * β - ν₁ * α = 1 →
    ∃ Λ' : PeriodPair, Λ'.ω₁ = (w366876 * Λ.ω₁ + ν₁ * Λ.ω₂) / p ∧ Λ'.ω₂ = α * Λ.ω₁ + β * Λ.ω₂ ∧
      (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * Λ'.ω₁ ∈ Λ.lattice) ∧
      (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * Λ'.ω₁ ∈ Λ.lattice → k = k') ∧
      |(Λ'.ω₂ / Λ'.ω₁).im| * ‖(w366876 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 = p * |(Λ.ω₂ / Λ.ω₁).im|

def w750601 : Prop :=
  ∀ (Λ : PeriodPair) (l : ℝ) (M : ℕ) (w366876 ν₁ : ℤ), w707386 Λ → 2 ≤ l → ‖Λ.ω₂ / Λ.ω₁‖ ≤ l →
    w366876.natAbs ≤ M → ν₁.natAbs ≤ M → (w366876 ≠ 0 ∨ ν₁ ≠ 0) →
      1 ≤ ‖(w366876 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ∧
      ‖(w366876 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 ≤ 5 * l * M ^ 2 * |(Λ.ω₂ / Λ.ω₁).im|

def w639727 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ℤ), (fun i => (ν i : ZMod p)) ≠ 0 →
    ∃ w366876 ν₁ α β : ℤ, w366876 * β - ν₁ * α = 1 ∧
      max w366876.natAbs ν₁.natAbs ≤ max (ν 0).natAbs (ν 1).natAbs ∧ ![(w366876 : ZMod p), ν₁] ≠ 0 ∧
      w859511 ![(w366876 : ZMod p), ν₁] = w859511 (fun i => (ν i : ZMod p))

def w323937 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) [Fact p.Prime] (w366876 ν₁ α β : ℤ) (f : ℂ → ℂ),
    (∀ z, ∀ ω ∈ Λ.lattice, f (z + ω) = f z) →
      ∑ k ∈ Finset.range p, f ((α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((w366876 * Λ.ω₁ + ν₁ * Λ.ω₂) / p)) =
        ∑ t : ZMod p, f (w734033 Λ ![(α : ZMod 2), β] (t • ![(w366876 : ZMod p), ν₁]))

def w165543 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ v864631) (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2), ν ≠ 0 → w857836 L j Λ (w859511 ν) →
      ∃ γ : L, ((γ : v864631) : ℂ) =
        ∑ t : ZMod p, (6 * Λ.weierstrassP (w734033 Λ h (t • ν)) ^ 2 - Λ.g₂ / 2)

def w609596 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ v864631) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2) (γ : L), 3 ≤ p → w707386 Λ →
    w857836 L j Λ (w859511 ν) →
    ((γ : v864631) : ℂ) =
      ∑ t : ZMod p, (6 * Λ.weierstrassP (w734033 Λ h (t • ν)) ^ 2 - Λ.g₂ / 2) → γ ≠ 0 →
      -(finrank ℚ L * Real.log (7 * p) + v563462 (finrank ℚ L) (ht j) p / 5) ≤
        Real.log ‖((γ : v864631) : ℂ)‖

def w912761 : Prop := w252001 → w609596

def w977479 : Prop := ∀ (L : IntermediateField ℚ v864631) [NumberField L] (j : L), 0 ≤ ht j

def w815377 : Prop :=
  ∀ (p d : ℕ) (h : ℝ), p.Prime → 0 ≤ h → v563462 d h p ^ 30 < p → 3 ≤ p ∧ 2 ≤ v563462 d h p

def w811269 : Prop :=
  ∀ (p d M : ℕ) (h G W W' I N Y : ℝ), 0 ≤ h → v563462 d h p ^ 30 < p → M ^ 4 ≤ p → 0 < G → 0 < W →
    0 ≤ I → 1 ≤ N → Y * N = p * I → N ≤ 5 * v563462 d h p * (M : ℝ) ^ 2 * I →
    -(d * Real.log (7 * p) + v563462 d h p / 5) ≤ Real.log G → W⁻¹ ≤ Real.exp (v563462 d h p / 100) →
    W ≤ p * W' → (1 ≤ Y → G ≤ 10 ^ 4 / W' ^ 4 * Real.exp (-π * Y)) → False

end w387988.w875162.w287950
