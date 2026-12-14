import P.M97843
import P.M92253
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w399838.w424436
open w581521 Matrix
open w581521.W (w039537 v699051)
theorem w105967 {σ K : Type} [Fintype σ] [Field K] {R : ℕ} {x : σ → K} : w436018 K R x ↔ w734571 R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
variable (F : Sc)
def w228005 : Prop := ∀ R (σ : Type) [Fintype σ] (S : Set (σ → ℂ)), w524132 R → Fintype.card σ ≤ R → (∀ x ∈ S, w734571 R x) →
  ∃ m ≤ F R, ∃ b : Module.Basis (Fin m) ℤ (Submodule.span ℤ S), ∀ i, w734571 (F R) (b i).1
def w864606 : Prop := ∀ R n (U : w508236 n), w524132 R → n ≤ R → (w496833 R U → w234091.w591806 U (F R)) ∧ (w234091.w591806 U R → w496833 R U)
def w493214 : Prop := ∀ D R, w224615 D R → ∃ m ≤ D.n, ∃ (E : Fin m → w063846) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, w224615 (E j) (F R) ∧ v699051 (E j) ∧ w599178 (F R) (π j) ∧ w599178 (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ (∀ y ∈ D.X, ∑ j, w039537 (ι j * π j) y = y) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 x = 0
def w057177 : Prop := ∀ D 𝔱 R, w224615 D R → w496833 R 𝔱 → v169275.One D 𝔱 → ∃ ρ : v169275.w816339 D 𝔱, (∀ i, w734571 (F R) (ρ.e i)) ∧ w943200 (F R) ρ.ω
def w329620 : Prop := ∀ D c 𝔱 U R, w545581 R D c 𝔱 → w933418.w014786 c 𝔱 U → ∃ D₁ w141602 φ z, w243304.w426908 c 𝔱 U D₁ w141602 φ z ∧ w224615 D₁ (F R) ∧ w496833 (F R) w141602 ∧
  w943200 (F R) φ ∧ w734571 (F R) z
def w973852 : Prop := ∀ (D : w063846) 𝔱 x R, w812906 R D.L → w496833 R 𝔱 → w380013.w871026 D 𝔱 x → ∃ δ₀, w851932.v405171 D 𝔱 δ₀ ∧ w599178 (F R) δ₀ ∧
  (∀ δ, w380013.w036862 D 𝔱 δ → ∃ P : Polynomial ℚ, δ = Polynomial.aeval δ₀ P) ∧ ∃ P : Polynomial ℂ, D.w046811 x = Polynomial.aeval (w933418.v083616 δ₀) P
end w399838.w424436
