import P.M86938

set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open scoped Classical

def w485109 : Prop := ∀ (n : ℕ) (f : ℂ → ℂ) (r η M : ℝ), DifferentiableOn ℂ f (Metric.ball 0 1) → 0 < r → r ≤ 1 →
  (∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f s‖ ≤ M) → (∀ s ∈ Metric.ball (0 : ℂ) r, ‖f s‖ ≤ η) →
    ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖f q‖ ≤ 2 * η / r ^ n + M / 2 ^ n
def w864901 : Prop := w189009 fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, w534867 D (D.w499190 3) k₀ u₀ ∧ (∀ y ∈ D.X, w225675 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, w816164 D Γ Y → w925012 D B (t i) l → w380327 D Γ l k f → (∃ C', ∀ y ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (w225675 D k f '' w409063 D (w093127 l)) C → ∃ y ∈ w409063 D (w093127 l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * w225675 D (k₀ + k) (u₀ * f) y)
def w998557 : Prop := ∀ (e : ℕ) (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (ψ : L) (δ a K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → (∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ,
    b ≠ 0 ∧ ∑ i, j (b i) * ψ⁻¹ ^ (i : ℕ) = 0) → I ≤ MvPolynomial.homogeneousSubmodule _ ℂ K →
  (K - a + e).choose e < Module.finrank ℂ I → (∀ P ∈ I, j.IsIntegralElem (j P * ψ ^ (δ * a))) → j.IsIntegralElem ψ
def w262011 : Prop := ∀ D₀ D ι N X, v699051 D₀ → v699051 D → w748115 D₀ D ι N X → (∀ w644953 ∈ w137743 D₀, ∃ ω ∈ w137743 D, ι * w644953 = ω * ι) ∧
  ∃ (d : ℕ) (ε : Fin d → w427199 D.n ℝ) (P : Fin d → w427199 D₀.n ℝ) (π : Fin d → Matrix (Fin D₀.n) (Fin D.n) ℝ), ∑ v, ε v = 1 ∧
    Submodule.span ℝ (Set.range ε) = Submodule.span ℝ (w093127 '' w137743 D) ∧
    Submodule.span ℝ (Set.range P) = Submodule.span ℝ (w093127 '' w137743 D₀) ∧ ∀ v, P v ≠ 0 ∧ ε v * ε v = ε v ∧ P v * P v = P v ∧
      (∀ w, (v ≠ w → ε v * ε w = 0) ∧ (P v ≠ P w → P v * P w = 0)) ∧ π v * w343542 ι = P v ∧ ε v * w343542 ι * π v = ε v ∧ π v * ε v = π v ∧
      (Finset.univ.filter fun w => P w * P v ≠ 0).card * D₀.n = D.n ∧ (ε v * w343542 ι)ᵀ * w825663 D.L ℝ * w343542 ι = (P v)ᵀ * w825663 D₀.L ℝ
def w819281 : Prop := ∀ D₀ D ι N X (t₀ : Fin 2 → w427199 D₀.n ℚ), v699051 D₀ → v699051 D → w748115 D₀ D ι N X →
  (∀ i, ∀ ω ∈ w137743 D₀, ω * t₀ i = t₀ i * ω) → ∃ t, w213904 D ι t₀ t
def w040726 : Prop := w189009 fun c D X y t => w524132 D ∧ w739545 D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, w039537 (t i) v = -v) → v = 0) ∧
  ∀ i, D.v463352 D (t i) ∧ t i * t i = 1 ∧ w039537 (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (w093127 '' w137743 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (w295602 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, w039537 (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, w925012 D B (t i) l → D.v463352 D l ∧ l * l = 1 ∧ w921278 ((X + B + 2) ^ c) l
def w342847 : Prop := w139441 fun c D X => ∀ B α y T, D.v463352 D α → w921278 B α → w379299 D (w093127 α) ∧ D.v463352 D α⁻¹ ∧ w921278 ((X + B + 2) ^ c) α⁻¹ ∧
  (w739545 D T y → w739545 D ((X + B + T + 2) ^ c) (w039537 α y)) ∧ (w467740 D T y → w467740 D ((X + B + T + 2) ^ c) (w039537 α y)) ∧
    (B = 1 → w921278 1 α⁻¹ → (w739545 D T y → w739545 D T (w039537 α y)) ∧ (w467740 D T y → w467740 D T (w039537 α y)))
def w541723 : Prop := ∀ (D : w063846) Γ Y w (κ : Type) [Fintype κ] (z : w295602 D.n ℝ → κ → ℂ), v699051 D → w816164 D Γ Y → 0 < w →
  (∀ i, w380327 D Γ 1 w (z · i)) → (∀ k f, D.w387038 3 (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) →
    (∃ I : Fin (v426578 D + 1) → κ, v658437 D.X fun y => z y ∘ I) ∧ ∀ Γ' Y' k f, w816164 D Γ' Y' → w380327 D Γ' 1 (w * k) f → Int D.X Set.univ k f z
def w219593 : Prop := ∀ (D : w063846) M w r (z : w295602 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.w387038 M w (z · i)) →
  (∀ k f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → ∃ A : Matrix (Fin (v426578 D + 1)) (Fin r) ℂ,
    v658437 D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, w816164 D Γ Y → w380327 D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x

end w581521.w569026
