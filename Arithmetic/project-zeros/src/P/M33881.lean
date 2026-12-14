module

public import P.M78906
public import P.M92805
public import P.M81092
public import P.M45704
public import P.M29208

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

def w519940 (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉

def w699599 (β₀ η : ℝ) (n : ℕ) (f : ℤ → ℕ) : Prop :=
  (∀ k, f k ≤ n) ∧ ∀ k, f k ≠ 0 → 0 ≤ k ∧ (k + 1) * η ≤ β₀

def w428658 {N : ℕ} (β₀ η : ℝ) (f : Fin N → ℤ → ℕ) : ℝ :=
  η * ∑ k ∈ Finset.Ico 0 (w519940 β₀ η), (∑ t, (f t k : ℝ)) / N

def w850815 : Prop :=
  ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N ∧ 1 ≤ M ∧ ((N * n * M : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, w699599 β₀ η n (f t)) ∧ c₁ * n ≤ w428658 β₀ η f ∧
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
      ∀ (w : w883580.w178017) (sc : w816080) (h : ℝ), v232698 c B x sc h →
      ∀ J : ∀ α : Fin N × Fin n × Fin M,
          w.w514595 sc ((fun _ => q) α) (w189047.w321324 (w189047.w225257 fun k => f α.1 k - α.2.1) h η),
        w.w839363 J (x ^ a')
          (h * (∑ α : Fin N × Fin n × Fin M,
              w189047.wt (w189047.w225257 fun k => f α.1 k - α.2.1) η n 0 (w519940 β₀ η)) * Real.log q +
            (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def w154273 {K B : ℕ} (g : Fin K → ℤ → ℕ) (g' : Fin B → Bool → ℤ → ℕ) (τ : L ≃ₐ[ℚ] L) :
    Fin K ⊕ Fin B → (L ≃ₐ[ℚ] L) → ℤ → ℕ
  | .inl t, τ' => if τ' = τ then g t else fun _ => 0
  | .inr t, τ' => g' t (decide (τ' = τ))

def w507207 : Prop :=
  ∀ w₀ : w883580.Field.v690086.w178017 L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∃ (K w865836 : ℕ) (g : Fin K → ℤ → ℕ) (g' : Fin w865836 → Bool → ℤ → ℕ), 1 ≤ K ∧ (w865836 : ℝ) ≤ C * K ∧
      ((K + w865836 : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t, w699599 β₀ η n (g t)) ∧ (∀ t b, w699599 β₀ η n (g' t b)) ∧
      c₁ * n ≤ w428658 β₀ η g ∧
      ∀ (w : w883580.Field.v690086.w178017 L), w.tov166225 = w₀.tov166225 →
      ∀ (sc : w816080) (h : ℝ), w108486 w c B x sc h → ∀ τ : L ≃ₐ[ℚ] L,
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
      ∀ J : ∀ ν : Fin K ⊕ Fin w865836,
          w.w464112 sc ((fun _ => q) ν) fun τ' => w189047.w321324 (w189047.w225257 (w154273 L g g' τ ν τ')) h η,
        w089674 w J (x ^ a')
          (h * (∑ ν : Fin K ⊕ Fin w865836, ∑ τ' : L ≃ₐ[ℚ] L,
              w189047.wt (w189047.w225257 (w154273 L g g' τ ν τ')) η n 0 (w519940 β₀ η)) * Real.log q +
            K * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

end Field

section w154684

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

def w556788 (K s : ℕ) (ψ : ℕ → ℕ) : ℤ → ℕ := fun i =>
  if 0 ≤ i ∧ i + s + 1 ≤ K then ψ ((K : ℤ) - 1 - s - i).toNat else 0

open Classical in
def w738418 {N I : ℕ} (η : ℝ) (w683382 : Fin N → Fin I) (start : Fin N → ℕ)
    (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : Fin I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ ν ∈ Finset.univ.filter (fun ν => w683382 ν = b), w697876 η (fun j => (ψ ν τ j : ℝ)) (start ν) u

open Classical in
def w636186 : Prop :=
  ∀ w₀ : w883580.Field.v690086.w178017 L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 10 →
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : w883580.Field.v690086.w178017 L), w.tov166225 = w₀.tov166225 → ∀ (sc : w816080) (h : ℝ), w108486 w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (N I : ℕ) (w683382 : Fin N → Fin I), (N : ℝ) ≤ x ^ a → (I : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun ν => w683382 ν = b).card : ℝ) ≤ x) →
    ∀ (start num : Fin N → ℕ) (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ ν τ j, ψ ν τ j ≤ num ν) → (∀ ν, (num ν : ℝ) ≤ x) →
      (∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0) →
      (∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ ν ν', ν ≠ ν' → w683382 ν = w683382 ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
        (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η) →
    ∀ D : ℝ, ∀ J : ∀ ν : Fin N, w.w464112 sc ((fun _ => q) ν) fun τ' =>
        w189047.w321324 (w189047.w225257 (w556788 K (start ν) (ψ ν τ'))) h η,
      w089674 w J (x ^ a) D (x ^ (-A)) →
      ∑ b, w417772 (w761053 L) K₀ (Real.log x) (w738418 L η w683382 start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, w917169 (Real.log x) (w738418 L η w683382 start ψ b) +
          ∑ b, (w917169 (Real.log x) (w738418 L η w683382 start ψ b) *
              v296260 (Real.log x) (w738418 L η w683382 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * w917169 (Real.log x) (w738418 L η w683382 start ψ b)) +
          C * ∑ ν, (num ν : ℝ) ^ 2 * Real.exp (-((start ν : ℝ) * η)) + I / Real.sqrt x

end w154684

end w920300
