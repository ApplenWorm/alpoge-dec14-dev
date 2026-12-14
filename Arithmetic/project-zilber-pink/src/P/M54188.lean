import P.M43630

set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix
open w692049 (w277309 w962158)
open W (w039537 w748115 v699051)
def w892880 (D : w063846) (U : w508236 D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def w266558 : Prop := ∀ n : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ m ≤ n, ∀ (v : Fin m → Fin m → ℤ) (S : Set (Fin m)) i, (∀ j k, |v j k| ≤ n) →
  v i ∉ Submodule.span ℤ (v '' S) → ∃ ν, ¬ (q : ℤ) ∣ ν ⬝ᵥ v i ∧ ∀ j ∈ S, (q : ℤ) ∣ ν ⬝ᵥ v j
def w214240 : Prop := ∀ n (L : w148367 n) T (R : w608183.w288919 L T) (V : Submodule ℂ (w295602 n ℂ)), (w715738 L).Nonempty → Lie.Sub L V →
  (∀ j, R.z j ∈ V → R.z (R.w571971 j) ∈ V) → ∀ i, (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V
def w493627 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y U (B : ℕ), D.w668408 U y → D.v699124 U B → w892880 D U →
  ∃ x 𝔱 δ, v261831 D y U 0 ((B + 2) ^ c) x 𝔱 δ ∧ 𝔱 ≤ U
def w795634 : Prop := ∀ D, v699051 D → ∃ n c : ℕ, ∀ y U (B : ℕ), D.w668408 U y → D.v699124 U B → w892880 D U →
  ∃ (D₁ : w063846) (ι : w271790 D D₁) (X N s : ℕ) (τ : Fin s → w427199 D₁.n ℚ), v699051 D₁ ∧ D₁.n ≤ n ∧ w748115 D D₁ ι X X ∧ X + N ≤ (B + 2) ^ c ∧ 0 < N ∧
    (∀ j, D₁.Hom D₁ (τ j) ∧ w962158 N (τ j)) ∧ (∀ a, a ∈ U ↔ ∀ j, τ j *ᵥ ι *ᵥ a = ι *ᵥ a) ∧
    ∀ M, 0 < M → 3 ∣ M → ∀ γ ∈ D.w499190 M, ∃ β ∈ D₁.w499190 M, ι * w277309 γ.1 = w277309 β.1 * ι
def w534679 : Prop := w266558 → w214240 → w493627 → w608183.w096297 → w608183.w164138 → w608183.w339430 → w608183.w745613 → w608183.w078328 → w795634
def w321748 : Prop := ∀ D D₁ (ι : w271790 D D₁) N X, v699051 D → v699051 D₁ → w748115 D D₁ ι N X → ∃ (e : ℕ) (j : w295602 D.n ℝ → ℂ), 0 < e ∧ e ≤ D₁.n ∧
  (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ Γ ≤ D.w499190 3, ∀ Γ₁ ≤ D₁.w499190 3, (∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * w277309 γ.1 = w277309 β.1 * ι) → ∀ k, ∀ f ∈ v208596 D₁ Γ₁ k,
    (fun y => j y ^ k * f (w039537 ι y)) ∈ v208596 D Γ (e * k)
def w878787 (S : w911996) : Prop := w926680.w926431 S → w795634 → w321748 → w584708 → w238320
end w581521.w209888
