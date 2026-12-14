module
public import P.M81064
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

structure w403676 (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ

namespace w403676
variable {Ω Ω' α β γ : Type}

def w249543 (μ : w403676 Ω) : Prop := (∀ ω, 0 ≤ μ.w ω) ∧ ∑ ω ∈ μ.supp, μ.w ω = 1

def w987722 (μ : w403676 Ω) (E : Ω → Prop) : ℝ := ∑ ω ∈ μ.supp with E ω, μ.w ω

def v359787 (μ : w403676 Ω) (f : Ω → ℝ) : ℝ := ∑ ω ∈ μ.supp, μ.w ω * f ω

def w536605 (μ : w403676 Ω) (X : Ω → α) : ℝ := ∑ x ∈ μ.supp.image X, negMulLog (μ.w987722 fun ω => X ω = x)

def w974530 (μ : w403676 Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.w536605 (fun ω => (X ω, Y ω)) - μ.w536605 Y

def v656763 (s : Finset Ω) : w403676 Ω := ⟨s, fun _ => 1 / #s⟩

def v227210 (μ : w403676 Ω) (ν : w403676 Ω') : w403676 (Ω × Ω') := ⟨μ.supp ×ˢ ν.supp, fun p => μ.w p.1 * ν.w p.2⟩

def v003468 (μ : w403676 Ω) (W : Ω → γ) : w403676 (Ω × Ω) :=
  ⟨(μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2,
    fun p => μ.w p.1 * μ.w p.2 / μ.w987722 fun ω => W ω = W p.1⟩

def w321621 (μ : w403676 Ω) (Y : Ω → β) (X : Ω → α) : Prop :=
  ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → X ω = X ω'

end w403676

section Field
variable {K : Type} [Field K] [NumberField K]

def v121985 (q : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ := -WithZero.log (q.valuation K x)

def w370835 (q : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm q.asIdeal)

def v818239 (x : K) : ℝ := Height.logHeight₁ x / finrank ℚ K

def v711957 (P : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K) :
    HeightOneSpectrum (𝓞 K) → Set K :=
  fun q => if q ∈ P then {y | y = x ∨ n q ≤ v121985 q (y - x)} else ∅

variable (K) in
def v447657 : Setoid K := Setoid.ker fun c : K => fun w : InfinitePlace K => ⌊Real.logb 2 (w c)⌋

end Field

structure v750023 (K : Type) [Field K] [NumberField K] where
  A' : Finset K
  n : HeightOneSpectrum (𝓞 K) → ℤ
  lam : Setoid K
  mu : Setoid K
  F : Setoid (K × K)

namespace v750023
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
  (σ τ₁ τ₂ : v750023 K)

def v008408 : w403676 (K × K × K) := w403676.v656763 (σ.A' ×ˢ B ×ˢ C)

def w630835 : ℝ :=
  (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) +
    (σ.v008408 B C).w974530 (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))

def w250974 : ℝ :=
  (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) +
    (σ.v008408 B C).w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) +
    (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
    (σ.v008408 B C).w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
    (σ.v008408 B C).w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))

def v225906 : Prop := σ.A' ⊆ A ∧ σ.A'.Nonempty ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, σ.F.r (a, c) (a', c') → σ.mu.r c c') ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, a * c = a' * c' → σ.mu.r c c' → σ.F.r (a, c) (a', c')) ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, v711957 P σ.n a = v711957 P σ.n a' → σ.F.r (a, c) (a', c))

def v155653 : Prop := v225906 P A C τ₁ ∧ (τ₂.A' = ∅ ∨ v225906 P A C τ₂) ∧ Disjoint τ₁.A' τ₂.A' ∧ τ₁.A' ∪ τ₂.A' = σ.A' ∧
  ∀ τ ∈ [τ₁, τ₂], σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F

def v463997 (f : v750023 K → ℝ) : ℝ := (#τ₁.A' / #σ.A' : ℝ) * f τ₁ + (#τ₂.A' / #σ.A' : ℝ) * f τ₂

def w163250 (ε : ℝ) : Prop := v155653 P A C σ τ₁ τ₂ ∧
  σ.w630835 P B C - v463997 σ τ₁ τ₂ (w630835 P B C) ≤ ε * (σ.w250974 P B C - v463997 σ τ₁ τ₂ (w250974 P B C)) ∧
  (v463997 σ τ₁ τ₂ (w250974 P B C) < σ.w250974 P B C ∨ τ₂.A' = ∅ ∧ τ₁.A' = σ.A' ∧ τ₁.lam = σ.lam ∧ τ₁.mu = σ.mu ∧
    τ₁.F = σ.F ∧ ∃ q ∈ P, τ₁.n = Function.update σ.n q (σ.n q + 1))

def w949345 (a c : K) : ℕ := #((σ.A' ×ˢ C).filter fun p => p.1 * p.2 = a * c ∧ σ.lam.r a p.1 ∧ σ.mu.r c p.2)

def w757149 (R₀ : ℕ) : Finset K := σ.A'.filter fun a => #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.w949345 C a p.2 < R₀)

def w587621 (ε κ : ℝ) (R₀ : ℕ) : Prop := v225906 P A C σ ∧
  (∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ v711957 P σ.n a = v711957 P σ.n a') ∧
  (#(σ.w757149 B C R₀) : ℝ) < κ / 2 * #σ.A' ∧ ∀ τ₁ τ₂ : v750023 K, ¬ w163250 P A B C σ τ₁ τ₂ ε

end v750023

def v581810 (K : Type) [Field K] [NumberField K] (κ K₁ : ℝ) (R₀ : ℕ) : Prop :=
  ∃ (T : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ),
    (∀ Γ ∈ T, Γ.Nonempty ∧ (0 : K) ∉ Γ) ∧ (∀ Γ, 0 ≤ wt Γ) ∧ ∑ Γ ∈ T, wt Γ = 1 ∧
    (∀ Γ ∈ T, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, v121985 q c = v121985 q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c') ∧
    (1 / 4 : ℝ) ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ ∧
    ∀ q ∈ S, 1 ≤ Δ q ∧
      ∑ Γ ∈ T, wt Γ * (∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q ∧
      κ ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * v121985 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2

end w387988.w898504
