module
public import P.M44901
public import P.M30483
public import P.M52190

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

def w202927 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : w178017 L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.w809109 ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : v052466) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.v804745 (lam ^ c) Y → w.w183439 ω Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.w223076 ω β q n (v108763 j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def w416668 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : w178017 L) (β : L ≃ₐ[ℚ] L) (sc : w816080) (g : w566519), w.w819806 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a → g.w616240 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.w223076 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def w796216 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : w178017 L) (m : ℕ) (ℓ : ℝ) (sc sc₁ : w816080) (g : w566519) (Lp : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w.w451918 c' sc g → w.w809109 ≤ ℓ →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (Lp * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (w785716 : Fin k → v298554 g Lp) (iA w563421 : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (w568087 : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ w568087 ∧ w568087 ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (w785716 α).n ≤ 2 * m ∧ Lp ≤ iA α ∧ iA α ≤ w563421 α ∧ w563421 α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (w563421 α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < w563421 α → (w785716 α).w785716 i = 1) ∧ (∀ α i, w563421 α ≤ i → (w785716 α).w785716 i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (w785716 α).w024352 μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * w568087 * w155627 (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (w785716 α).w024352 (r α * μ) ≤ (∑ α, r α) * w568087 * w155627 (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (w785716 α).n ≤ 4 * (∑ α, r α) * w568087 + k * ℓ ^ c ∧
      ∀ (w745446 w468415 : L ≃ₐ[ℚ] L) (w875734 : ℕ) [NeZero w875734] (w430843 : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ w875734 → Real.log w875734 ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ w430843 (w785716 α).n + 1 ∧ w430843 (w785716 α).n + 1 ≤ w875734 ∧
          Real.exp (ℓ ^ c) ≤ w430843 (w785716 α).n + 1) →
        ∀ (w412579 : ∀ α, w.w514595 sc₁ w745446 (w430843 (w785716 α).n + 1) (g.w771401 (iA α) (w563421 α)))
          (JB : ∀ α, w.w514595 sc w468415 w875734 ((w785716 α).w114037 (iA α))),
          w.w839363 w412579 ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (w430843 (w785716 α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.w839363 JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

end w883580.Field.v690086
