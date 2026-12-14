module
public import P.M47247

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {F : Type} [Field F] [NumberField F]

def w715702 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  max 1 (⨆ f : Fin q, ⨆ i : Fin N, ⨆ j : Fin N, house ((B f i j : 𝓞 F) : F))

def w577833 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N) (x : Fin N → F) : F :=
  ∑ j : Fin N, ((B f i j : 𝓞 F) : F) * x j

def w386711 {q N : ℕ} (T : Finset (FinitePlace F)) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (w285502 T) + Real.log (w715702 B)

def w155753 (w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (w254510 : InfinitePlace F → Fin q) (w461042 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (w577833 B (w254510 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (w577833 B (w461042 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (w939421 N q d t u : ℝ) * w386711 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → v818239 ξ ≤ J / ((u : ℝ) + 1)

def w908331 {N : ℕ} (B : Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (w715702 fun _ : Fin 1 => B)

def w382396 (w955000 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N D t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = D → ∀ (σ : F →+* ℂ)
    (B : Matrix (Fin N) (Fin N) (𝓞 F)), B.det ≠ 0 →
  ∀ (y : Fin (N - 1) → Fin N → ℤ), LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
  ∀ (c : Fin N → ℝ) (J : ℝ), (∀ i, c i ≤ 1) → ∑ i, c i ≤ -(1 / ((t : ℝ) + 1)) →
    (∀ i b, ‖σ (w577833 (fun _ : Fin 1 => B) 0 i fun j => (y b j : F))‖ ≤ Real.exp (c i * J)) →
    (w955000 N D t u : ℝ) * w908331 B ≤ J →
    ∃ ξ : Fin N → ℤ, ξ ≠ 0 ∧ (∀ b, ξ ⬝ᵥ y b = 0) ∧ Real.log (w646365 ξ) ≤ J / ((u : ℝ) + 1)

end w439130.v447140.v804606
