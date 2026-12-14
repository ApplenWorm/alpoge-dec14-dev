module
public import P.M89985

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

def w807021 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (s : ℕ) : ℝ :=
  ∑ ℓ : Λ, (w189047.w225257 fun j => f ℓ j + s - m).wt η m 0 (w355499 η)

def w835935 (w : w178017) (sc : w816080) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (θ : ℝ≥0) (Hn J w669983 w535563 lo U w948122 w534851 w835165 w089193 w227138 w943703 w682902 w396146 w797563 w418186 w293008 : ℝ) : Prop :=
  ∀ (s : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), s < m → 1 ≤ e s →
    Hn * J * 2 ^ e s ≤ (2 : ℝ) ^ e (s + 1) → (∀ α ≤ m, w669983 ≤ e α ∧ (e α : ℝ) + 1 ≤ w535563) →
    1 / 2 + 2 * (θ : ℝ) ≤ A → A ≤ 1 → 0 ≤ D → D + h * w807021 η m f (s + 1) * Real.log 2 + w227138 ≤ w948122 →
    R + w943703 ≤ w534851 → 0 ≤ o → o + w682902 ≤ w835165 → 0 ≤ ε → ε ≤ w089193 → Uc ≤ U →
    w535563 * Real.log 2 + w293008 ≤ Uc →
    ∀ st : w189929 w sc h η m f e A D R o ε,
      ∃ st' : w189929 w sc h η m f (w063115 e s) (A - 2 * θ)
          (D + A * h * (w807021 η m f (s + 1) - w807021 η m f s) * Real.log 2 + w227138) (R + w943703) (o + w682902) (ε + w396146),
        ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w773381 A (w323308 m f))) st.y lo Uc δ →
          w648824.w974681 sc (w858600 h η (w773381 (A - 2 * θ) (w323308 m f))) st'.y lo (Uc - w797563) (δ + w418186)

def w402824 (w : w178017) (sc : w816080) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (w669983 w535563 lo U w948122 w534851 w835165 w227138 w943703 w682902 w396146 w797563 w418186 w293008 : ℝ) : Prop :=
  ∀ (e₀ : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), (∀ α ≤ m, w669983 ≤ e α ∧ (e α : ℝ) + 1 ≤ w535563) →
    w669983 ≤ e₀ ∧ (e₀ : ℝ) + 1 ≤ w535563 → A ≤ 1 → 0 ≤ D → D + w227138 ≤ w948122 → R + w943703 ≤ w534851 → 0 ≤ o → o + w682902 ≤ w835165 →
    Uc ≤ U → w535563 * Real.log 2 + w293008 ≤ Uc →
    ∀ st : w189929 w sc h η m f e A D R o ε,
      ∃ st' : w189929 w sc h η m f (Function.update e 0 e₀) A (D + w227138) (R + w943703) (o + w682902) (ε + w396146),
        ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w773381 A (w323308 m f))) st.y lo Uc δ →
          w648824.w974681 sc (w858600 h η (w773381 A (w323308 m f))) st'.y lo (Uc - w797563) (δ + w418186)

end w920300.w771498
