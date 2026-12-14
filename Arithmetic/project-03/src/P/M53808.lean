module
public import P.M53531
public import P.M07829

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w773670 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Set F), IntermediateField.adjoin ℚ S = ⊤ →
    ∃ T : Finset F, (T : Set F) ⊆ S ∧ T.card ≤ finrank ℚ F ∧ IntermediateField.adjoin ℚ (T : Set F) = ⊤

def w008676 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (L : Finset (Fin n → K)), (∀ l ∈ L, l ≠ 0) → L.card ≤ N →
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ N) ∧ ∀ l ∈ L, ∑ i, (c i : K) * l i ≠ 0

def w385454 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (θ : F), (∀ σ τ : F →ₐ[ℚ] ℂ, σ θ = τ θ → σ = τ) →
    IntermediateField.adjoin ℚ {θ} = ⊤

def w983496 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Finset F), IntermediateField.adjoin ℚ (T : Set F) = ⊤ →
    ∃ c : F → ℕ, (∀ t, c t ≤ finrank ℚ F ^ 2) ∧ IntermediateField.adjoin ℚ {∑ t ∈ T, (c t : F) * t} = ⊤

def w424858 : Prop := w008676 → w385454 → w983496

def w511076 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F), IsIntegral ℤ α → IntermediateField.adjoin ℚ {α} = ⊤ →
    |(discr F : ℝ)| ≤ |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)|

def w551664 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F),
    log |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)| ≤
      2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ α + (finrank ℚ F : ℝ) ^ 2 * log 2

def w099134 : Prop := w773670 → w983496 → w511076 → w551664 → v647082

end w439130.w165611
