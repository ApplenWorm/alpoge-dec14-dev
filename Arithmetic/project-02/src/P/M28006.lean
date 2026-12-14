import P.M14867

noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace w439130.w705092.w113691

def w308967 (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), w742906 g A →
  (∀ w ∉ S, w060234 g A w.1) → ∀ m : ℕ, 0 < m → w630947 m (v973109 A E) (m * finrank F E *
    (a * w563039 (S : Set (FinitePlace F)) + b * Real.log |(NumberField.discr F : ℝ)| + B))

theorem w267110 (g r : ℕ) (ε B : ℝ) : w466439 g r ε B ↔ w308967 g r (1 + ε) (1 + ε) B := by
  simp only [w466439, w308967, mul_add (1 + ε)]

def w608852 : Prop := ∀ a < (1 : ℝ), ∀ b B, ¬ w308967 2 1 a b B

def w265557 : Prop := ∀ b < (1 : ℝ), ∀ a B,
  ¬ w308967 2 2 a b B ∧ ∀ r, 2 ≤ r → ¬ w308967 (2 * r - 1) r a b B

end w439130.w705092.w113691
