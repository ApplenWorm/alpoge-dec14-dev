module
public import P.M74610
public import P.M10891
public import P.M07498

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def w609311 {σ₀ σ₁ : Type} (n : ℕ) (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁)
    (w501155 : L ≃ₐ[ℚ] L) (A₀ : Finset (σ₀ ⊕ σ₁)) (t : ℝ) : ℝ :=
  t * ∑ τ' : L ≃ₐ[ℚ] L, w604244 n (b (some (.inr j), τ')) +
    ∑ m ∈ Finset.range n, (∫ μ in Set.Ioi (0 : ℝ),
      ((b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, w604244 n (b (some γ, τ'))

open Classical in
structure w450954 (w : w178017 L) (ω : v052466) (n : ℕ) (T w139207 w838590 τ w453407 ε e₁ R B : ℝ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (w501155 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (k : ℕ) (V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L)
    (cN : Fin k → ℤ) (D : w904492.v999155 w.W.M k) : Prop where
  hT : 100 ≤ T
  hn : ∀ P ∈ ω.S, n * Real.log P ≤ T
  hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T
  hb : ∀ i, w849085 n (b i)
  w342570 : 100 ≤ w139207
  w536209 : ∀ i m μ, (b i m μ : ℝ) ≤ w139207
  he₁ : e₁ ≤ w139207
  w065041 : w139207 ^ 2 * T ^ 2 + 1 ≤ R
  hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < w838590
  w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ)
  hint : ∀ m μ, b (some (.inr j), w501155) m μ ≤ b (none, w501155) m μ ∧
    b (none, w501155) (m + 1) μ ≤ b (some (.inr j), w501155) m μ
  hk : 3 ≤ k
  w328243 : ∀ m μ, (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≠ 0 → μ ≤ w139207 ∧
    2 * μ / k ≤ (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ∧
    (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≤ μ
  heq : ∀ τ', τ' ≠ w501155 → b (none, τ') = b (some (.inr j), τ')
  hV : ∀ α, Loc (V α)
  hω : w.w231743 ω
  w916902 : w.w809109 ≤ T
  w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w.w356504 P n τ E V
  hτ : 0 ≤ τ
  w727537 : τ ≤ w453407
  w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * w453407 ≤ 1 / 2
  hc : Function.Injective cN
  hneg : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  w463900 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2
  w968356 : ω.w953472 ε fun P => Function.Injective fun v => (cN v : ZMod P)
  hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))
  hR : ∀ v, (D.R v : ℝ) ≤ R
  hfin : ∀ v, w.w152852 (D.z v)
  hD : ∀ v, w.v319926 (D.z v) ≤ B
  w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
    w.w356504 P n τ E V →
    dist (w.v040221 P (D.z v)) (w.v886128.v896483 P n b
      (w026286 E (none, w501155) (some (.inr j), w501155) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁
  hε : (k + 2) * ε ≤ 1 / 2
  hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ

end w883580.Field.v690086
