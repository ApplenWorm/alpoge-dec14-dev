import Mathlib

set_option autoImplicit false
noncomputable section
namespace w957154.Z
open MeasureTheory Filter Topology Metric Set
open scoped NNReal ENNReal

def w556088 : Prop := ∀ N (Γ : ℕ → Set ((Fin N → ℂ) → (Fin N → ℂ))), (∀ n, ∀ β ∈ Γ n, 0 < n ∧ (∀ O ⊆ ball 0 1, IsOpen O → IsOpen (β '' O)) ∧ LipschitzOnWith (1 / 100) β (ball 0 1)) →
  (∀ m n, ∀ β ∈ Γ m, ∀ γ ∈ Γ n, MapsTo β (ball 0 1) (ball 0 (1 / 4)) → MapsTo γ (ball 0 1) (ball 0 (1 / 4)) → β ∘ γ ∈ Γ (m + n)) →
  (∀ m n, ∀ β ∈ Γ m, ∀ β' ∈ Γ (m + n), ∀ z ∈ ball (0 : (Fin N → ℂ)) (1 / 8), ∀ z' ∈ ball (0 : Fin N → ℂ) 1, β z = β' z' → ∃ γ, (γ ∈ Γ n ∨ n = 0 ∧ γ = id) ∧ γ z' = z ∧ EqOn β' (β ∘ γ) (ball 0 1)) →
    ∃ V, IsOpen V ∧ ball 0 (1 / 16) ⊆ V ∧ V ⊆ ball 0 (1 / 10) ∧ ∀ n, ∀ β ∈ Γ n, (β '' V ∩ V).Nonempty → MapsTo β V V
def w712585 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Set Ω) (u P : ℕ → ℝ) (c : ℝ), 0 < c →
  (∀ j, MeasurableSet (A j) ∧ c ≤ μ.real (A j) ∧ ∀ m, μ.real (A j ∩ A (j + m)) ≤ u m) → u 0 = 1 → P 0 = 0 → (∀ m, 0 ≤ P m ∧ ∑ j ∈ Finset.range m, P j ≤ 1) →
  (∀ n > 0, u n ≤ ∑ m ∈ Finset.range (n + 1), P m * u (n - m)) → HasSum P 1 ∧ Summable fun m => m * P m
def w554999 : Prop := ∀ (ι : Type) [Fintype ι] (M : Set (ι → ℂ)) (π σ h : (ι → ℂ) → ℂ) (q : Polynomial ℂ) (e K : ℝ) (F : Finset ℂ), 0 < e → q ≠ 0 →
  Continuous π → Continuous σ → Continuous h → IsCompact (M ∩ π ⁻¹' closedBall 0 e) → (∀ x ∈ M, σ x ≠ 0 → ∃ s, AnalyticAt ℂ s (π x) ∧ s (π x) = x ∧
    map s (𝓝 (π x)) = 𝓝[M] x ∧ (∀ᶠ τ in 𝓝 (π x), π (s τ) = τ) ∧ HasDerivAt (fun τ => σ (s τ) ^ 2) (h x) (π x)) →
  (∀ τ ∉ F, ‖τ‖ ≤ e → ∀ T : Finset (ι → ℂ), (∀ x ∈ T, x ∈ M ∧ π x = τ) → ‖q.eval τ‖ ≤ K * ∏ x ∈ T, ‖σ x‖ ^ 2) →
  {x ∈ M | π x = 0 ∧ σ x ≠ 0 ∧ ¬ ∃ s, AnalyticOnNhd ℂ s (ball 0 e) ∧ s 0 = x ∧ ∀ τ ∈ ball (0 : ℂ) e, s τ ∈ M ∧ π (s τ) = τ ∧ σ (s τ) ≠ 0}.encard ≤
    (q.roots.filter (‖·‖ ≤ e)).card
def w574292 : Prop := ∀ k (R e : ℝ) (D : ℕ) (b : (Fin k → ℂ) × (Fin k → ℂ) → ℝ≥0∞), Measurable b → (∀ᵐ p : (Fin k → ℂ) × (Fin k → ℂ), ∃ T : Multiset ℂ, T.card ≤ D ∧
  ∀ᵐ τ : ℂ, b (p.1 + τ • p.2, p.2) ≤ (T.filter (‖· - τ‖ ≤ e)).card) →
    ∫⁻ p in ball 0 R ×ˢ ball 0 1, b p ≤ D * .ofReal (e ^ 2) * volume (ball (0 : (Fin k → ℂ)) (R + 1) ×ˢ ball (0 : (Fin k → ℂ)) 1)
def w413139 (ι : Type) : Type := Submodule ℂ (ι → ℂ)
def w413139.s {ι : Type} (J : w413139 ι) : Submodule ℂ (ι → ℂ) := J
def w413139.d {ι : Type} [Fintype ι] (J : w413139 ι) (v : ι → ℂ) : ℝ := infDist v (J.s : Set (ι → ℂ))
instance (ι : Type) [Fintype ι] : TopologicalSpace (w413139 ι) := .induced w413139.d inferInstance
instance (ι : Type) [Fintype ι] : MeasurableSpace (w413139 ι) := .comap w413139.d inferInstance
def w476069 : Prop := ∀ (ι : Type) [Fintype ι], CompactSpace (w413139 ι) ∧ PolishSpace (w413139 ι) ∧ BorelSpace (w413139 ι) ∧
  IsLocallyConstant fun J : w413139 ι => Module.finrank ℂ J.s

end w957154.Z
