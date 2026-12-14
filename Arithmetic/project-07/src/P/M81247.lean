module
public import P.M73202

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame
open Polynomial NumberField Height Module

def w521816 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, w997543 f ≤ η →
    w313817 f 0 ≤ η → w313817 f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + w313817 f t)

def w860689 : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), w893323 f t y i ≠ 0) → (∀ i : Fin (a * N + 4), w541756 N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, v407544 N f w → w (w893323 f t y (q w)) = 1) ∧
        v739766 N (a * N) * w313817 f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (w541756 N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (w541756 N f t y (q w))) + C * finrank ℚ F

def w994020 (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, w997543 f ≤ η → w313817 f 0 ≤ η →
      w313817 f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ w912490 N f ∧ η ≤ w313817 f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < w313817 f t) → W.card ≤ k

def w122281 : Prop := w521816 → w860689 → ∀ 𝒟 : Set ℕ, v689195 𝒟 → w994020 𝒟

end w439130.w642147.Frame
