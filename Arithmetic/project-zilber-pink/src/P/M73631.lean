import P.M58780

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
namespace F

def w982208 : Prop := ∀ (D : w063846) (M : ℕ) U y, 0 < M → 3 ∣ M → D.w496948 U y → ∃ C : ℕ, ∀ (w : ℕ) (ι : Type) [Fintype ι]
  (f : ι → w295602 D.n ℝ → ℂ), (∀ i, D.w387038 M w (f i)) → (LinearIndependent ℂ fun i (x : D.v460018 U y) => f i x) →
    Fintype.card ι ≤ C * (w + 1) ^ D.w457948 U y
def w832119 : Prop := ∀ (D : w063846) U y, D.w496948 U y → ∃ (Φ : (Fin (D.w457948 U y) → ℂ) → w295602 D.n ℝ) (r : ℝ), 0 < r ∧ Φ 0 = y ∧
  (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.v460018 U y) ∧ DifferentiableOn ℂ (fun w => D.co D.y₀ (Φ w)) (Metric.ball 0 r) ∧
  Function.Injective (fderiv ℂ (fun w => D.co D.y₀ (Φ w)) 0)
def w559378 : Prop := ∀ D : w063846, IsClosed D.X ∧ ContinuousOn (D.co D.y₀) D.X
def w834153 : Prop := ∀ (D : w063846) (M : ℕ) (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
    ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ w059429 (D.w499190 M) K
def w284941 : Prop := w911354 fun D _ κ _ θ => ∀ U y c₀, D.w496948 U y → ∀ q : Fin (D.w457948 U y + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (D.w457948 U y + 1)) ℂ, R ≠ 0 ∧
    ∀ x ∈ D.v460018 U y, θ x c₀ ≠ 0 → eval (w810138.F.v343061 θ c₀ x) (aeval q R) = 0
end F

end w581521
