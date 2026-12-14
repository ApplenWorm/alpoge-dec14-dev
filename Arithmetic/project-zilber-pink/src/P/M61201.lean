import P.M76459
import P.M19799
import P.M93254

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex MvPolynomial
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430)

def w871141 {a b : Type} (A : Matrix a b ℚ) : Matrix a b ℂ := A.map (Rat.cast : ℚ → ℂ)
def w277309 {n : ℕ} (γ : w473129 n) : w427199 n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
section
variable (D : w063846)
def w770535 (y v : w295602 D.n ℝ) : ℝ := v ⬝ᵥ D.w569409 y *ᵥ v
def w524132 : Prop := ∃ ω ∈ w137743 D, ∀ q : ℚ, ω ≠ q • 1
def w472791 : Prop := ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.w290982 D.L J E A ⊤),
  Lie.w296332 E ∧ P.v359527 ∧ Aᵀ = A ∧ 2 ≤ r
structure v468098 (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) : Prop where
  w996675 : v699051 D ∧ w524132 D ∧ w472791 D ∧ y ∈ D.X
  inv : ∀ i, D.v463352 D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ w137743 D, ω * t i = t i * ω) ∧ w039537 (t i) y = y
  tr : ∀ v ∈ D.pp y, (∀ i, w039537 (t i) v = -v) → v = 0
  nd : ∀ i, ∃ P ∈ Submodule.span ℝ (w093127 '' w137743 D), P ≠ 0 ∧ P * P = P ∧ ∀ W : Submodule ℝ (w295602 D.n ℝ),
    (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, w039537 (t i) v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥
structure w651324 (t : w427199 D.n ℚ) (H : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : w295602 D.n ℝ) : Prop where
  hom : v699051 H ∧ φ.rank = H.n ∧ ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ c *ᵥ w729349 (φ *ᵥ x) = 0
  w373349 : (fun x => w039537 φ x + c) '' H.X = w409063 D (w093127 t)
  w481399 : (∀ ω ∈ w137743 D, ∃ ω' ∈ w137743 H, ω * φ = φ * ω') ∧ ∀ ω' ∈ w137743 H, ∃ ω ∈ w137743 D, ω * φ = φ * ω'
  w825663 : ∃ q : ℚ, 0 < q ∧ φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ
variable {D} {m k : ℕ} (ρ : Fin D.n → w427199 m ℚ) (ψ a : w427199 m ℚ)
def w373212 (x : w295602 D.n ℂ) : w427199 m ℂ := ∑ i, x i • w871141 (ρ i)
def w697109 (φ : Matrix (Fin D.n) (Fin k) ℚ) : Set (w427199 m ℂ) :=
  {c | c * w871141 a = w871141 a * c ∧ ∀ x, c * w373212 ρ (w871141 φ *ᵥ x) = w373212 ρ (w871141 φ *ᵥ x) * c}
structure w055914 (y : w295602 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : w427199 m ℚ) : Prop where
  w319400 : e * e = e ∧ eᵀ * ψ = ψ * e ∧ w871141 e ∈ w697109 ρ a φ ∧ ∀ x, w373212 ρ (w871141 φ *ᵥ x) * w871141 e = 0 → x = 0
  iso : ∀ c ∈ w697109 ρ a φ, w871141 e * c * w871141 e * w373212 ρ (v337716 y) = w373212 ρ (v337716 y) * (w871141 e * c * w871141 e)
  ext : ∃ Ψ : w427199 m (MvPolynomial (Fin m × Fin m) ℚ), ∀ g G : w427199 m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * w871141 ψ * g = w871141 ψ → g * (1 - w871141 e) = 1 - w871141 e → (∀ c ∈ w697109 ρ a φ, w871141 e * c * w871141 e * g = g * (w871141 e * c * w871141 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {w871141 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * w871141 e = g * w871141 e ∧
      Gᵀ * w871141 ψ * G = w871141 ψ ∧ (∀ c ∈ w697109 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * w373212 ρ x = w373212 ρ x' * G) ∧
      ∀ x, ∃ x', G * w373212 ρ (w871141 φ *ᵥ x) = w373212 ρ (w871141 φ *ᵥ x') * G
structure w704127 (y : w295602 D.n ℝ) (z : w427199 m ℝ) (t : Fin 2 → w427199 D.n ℚ) (e : Fin 2 → w427199 m ℚ) : Prop where
  cut : v468098 D y t
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0
  w051283 : ∀ c : w427199 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  w481399 : ∀ i (c : w427199 m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  gen : ∃ p ∈ Algebra.adjoin ℝ {w093127 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (h : Fin 2 → w427199 D.n ℝ) (A : Fin 2 → w427199 m ℝ),
    (∀ i, h i ∈ w997872 D ∧ h i * w093127 (t i) = w093127 (t i) * h i ∧ IsUnit (A i) ∧ A i * w093127 a = w093127 a * A i ∧
      ∀ j, A i * w093127 (ρ j) = (∑ l, h i l j • w093127 (ρ l)) * A i) →
    (w093127 (e 0) * p).rank ≤ (w093127 (e 1) * (A 1)⁻¹ * A 0 * w093127 (e 0) * p).rank + 2
  sub : ∀ i, ∃ H φ c y' t', w651324 D (t i) H φ c ∧ v468098 H y' t' ∧ ∀ j, ∃ H' φ' c' e', w651324 H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ w697109 ρ a φ, b * w871141 e' = w871141 e' * b) ∧ w055914 ρ ψ a (w039537 φ y' + c) (φ * φ') e'
end
def w230289 (D : w063846) (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) : Prop := ∃ m ρ ψ a z e, w704127 (m := m) ρ ψ a y z t e
def v782114 (D : w063846) : Prop := ∃ y t, w230289 D y t
def w356848 : Prop := ∀ D, v699051 D → w524132 D → w472791 D → v782114 D

section
variable (D : w063846)
def w816164 (Γ : Subgroup (w473129 D.n)) (Y : ℕ) : Prop := Γ ≤ D.w499190 3 ∧ 0 < Γ.relIndex (D.w499190 3) ∧ Γ.relIndex (D.w499190 3) ≤ Y
def v974137 (l : w427199 D.n ℚ) (f : w295602 D.n ℝ → ℂ) : Prop := D.w750543 f ∧ ∃ (C : ℝ) (j : ℕ), ∀ y ∈ w409063 D (w093127 l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j
def w380327 (Γ : Subgroup (w473129 D.n)) (l : w427199 D.n ℚ) (k : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop := v974137 D l f ∧
  ∀ γ ∈ Γ, w277309 γ * l = l * w277309 γ → ∀ y ∈ w409063 D (w093127 l), f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y
def w300119 (B : ℕ) (α : w427199 D.n ℚ) : Prop := D.v463352 D α ∧ w093127 α ∈ w997872 D ∧ w921278 B α
def w925012 (B : ℕ) (t l : w427199 D.n ℚ) : Prop := ∃ α, w300119 D B α ∧ l * α = α * t
def w783655 (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) (η : ℝ) (B : ℕ) (l : Fin 2 → w427199 D.n ℚ) (x : w295602 D.n ℝ) : Prop := w467740 D B x ∧
  (∀ i, w039537 (l i) x = x) ∧ ∃ h ∈ w997872 D, ∀ i v, w770535 D (h *ᵥ y) ((w093127 (l i) * h - h * w093127 (t i)) *ᵥ v) ≤ η * w770535 D y v
def Span {r : ℕ} (A : Set (w295602 D.n ℝ)) (P : (w295602 D.n ℝ → ℂ) → Prop) (z : w295602 D.n ℝ → Fin r → ℂ) : Prop :=
  (∀ i, P (z · i)) ∧ ∀ f, P f → ∃ b, ∀ y ∈ A, f y = b ⬝ᵥ z y
end
def w671555 (R : ∀ D : w063846, w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) → Prop) {T : Type} (Q : T → Prop)
    (P : ℕ → T → ∀ D : w063846, ℕ → w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, ∃ c τ, Q τ ∧
  ∀ D ι X t, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι t₀ t → P c τ D X (w039537 ι y₀) t
abbrev w189009 (P : ℕ → ∀ D : w063846, ℕ → w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) → Prop) : Prop :=
  w671555 v468098 (fun _ : Unit => True) fun c _ => P c
def w139441 (P : ℕ → w063846 → ℕ → Prop) : Prop := ∀ n, ∃ c : ℕ, ∀ (D : w063846) (X : ℕ), D.n ≤ n → v699051 D → |(w825663 D.L ℤ).det| ≤ X → P c D X

def w260610 : Prop := ∀ (D : w063846) (α : w427199 D.n ℚ) (q : ℕ), v699051 D → w472791 D ∨ (∃ D₀ ι X, v699051 D₀ ∧ w472791 D₀ ∧ w748115 D₀ D ι X X) →
  D.v463352 D α → q.Coprime 3 → (∀ i j, ((α - 1) i j / 3).den ∣ q) → w093127 α ∈ w997872 D
def w076074 : Prop := w189009 fun c D X y₀ _ => ∀ Z y, w739545 D Z y → ∃ α, w300119 D ((X + Z + 2) ^ c) α ∧ w056596 D 1 (w039537 α y₀) y
def w158966 : Prop := w189009 fun c D X y₀ _ => ∀ Z, ∀ h ∈ w997872 D, w739545 D Z (h *ᵥ y₀) → ∃ α, w300119 D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * w770535 D (h *ᵥ y₀) ((w093127 α - h) *ᵥ v) ≤ w770535 D y₀ v
def w797037 : Prop := w139441 fun c D X => ∀ (B : ℕ) (l : Fin 2 → w427199 D.n ℚ) x, 0 < B → (∀ i, D.v463352 D (l i) ∧ w921278 B (l i) ∧
  w039537 (l i) x = x) → w739545 D B x → ∃ x', w467740 D ((X + B + 2) ^ c) x' ∧ w056596 D (1 / B) x' x ∧ ∀ i, w039537 (l i) x' = x'
def w008321 : Prop := w139441 fun c D X => ∀ Γ Y B, w816164 D Γ Y → ∃ s : Finset (w427199 D.n ℚ × w295602 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.v463352 D l → w921278 B l → w039537 l x = x → w739545 D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * w277309 γ = w277309 γ * l ∧ w039537 p.1 p.2 = p.2 ∧
    w056596 D (1 / B) p.2 (v089970 γ x)
def w769829 : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, w139441 fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯, X + 2 ≤ T ∧
  T ≤ (X + 2) ^ c ∧ ∃ y₁, w739545 D T y₁ ∧ ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → w295602 D.n ℝ) (h : w295602 D.n ℝ),
    Lie.w387038 D.L y₁ h τ κ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁ ∧ (∀ j, C * Real.log T ≤ τ j) ∧
    (∀ t, w964983.w379299 D (w093127 t) → w921278 T t → w039537 t y = y → w039537 t h = h) ∧ ∀ μ : ℝ, ∃ S : Set (w295602 D.n ℤ),
      (∀ v ∈ S, w770535 D y₁ (w729349 (w684624 v)) ≤ T) ∧ ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν =
        Submodule.span ℝ ((fun v => w729349 (w684624 v)) '' S)
def w024916 : Prop := w139441 fun c D X => ∀ Γ Y l (B k κ : ℕ) f, w816164 D Γ Y → D.v463352 D l → l * l = 1 → w921278 B l → 0 < k → w380327 D Γ l k f →
  (∀ y ∈ w409063 D (w093127 l), w225675 D k f y ≤ 1) → ∀ y ∈ w409063 D (w093127 l), ¬ w739545 D ((X + Y + B + k + κ + 2) ^ c) y → w225675 D k f y ≤ Real.exp (-κ)
def w642604 : Prop := w139441 fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : w295602 D.n ℂ →L[ℂ] ℂ), w739545 D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.w569409 y).map ofReal *ᵥ v‖) → ∃ f, D.w387038 3 k f ∧ (∀ x ∈ D.X, w225675 D k f x ≤ c) ∧
    ∀ x, w056596 D (1 / k) x y → ‖f x * D.w825404 (w964983.w595371 D y) x ^ k / √(w964983.v376252 D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
def w412839 : Prop := w139441 fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : w295602 D.n ℝ → Fin r → ℂ,
  (∀ i, D.w387038 M w (z · i)) ∧ ∀ k f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
def w078078 : Prop := w139441 fun c D _ => ∀ M w (s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.w387038 M w (s · i)) →
  (∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.w750543 g → ∃ f, D.w387038 M k f ∧ w488775 D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → v592540 D v f y = v592540 D v g y) ∧
    ∀ x ∈ D.X, w810138.w478944 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.w499190 M, x = v089970 γ y
def w558388 : Prop := ∀ D Γ Y k k' f g φ, v699051 D → w524132 D → w816164 D Γ Y → w380327 D Γ 1 (k + k') f → w380327 D Γ 1 k' g → (∃ y ∈ D.X, g y ≠ 0) →
  D.w750543 φ → (∀ y ∈ D.X, f y = φ y * g y) → w380327 D Γ 1 k φ
def w711017 : Prop := ∀ D₀, v699051 D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X Γ Y k j (f : Fin j → w295602 D.n ℝ → ℂ), v699051 D → D.n ≤ n → w748115 D₀ D ι X X →
  w816164 D Γ Y → (∀ i, w380327 D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ v426578 D
def w303248 : Prop := ∀ w₀, 0 < w₀ → w189009 fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : w295602 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.w387038 M w) z → v200799 D M w z ((X + M + 2) ^ c)
def w548262 : Prop := ∀ e, ∃ c : ℕ, ∀ (f g : (Fin e → ℂ) → ℂ) (p q : Fin e → ℂ), DifferentiableOn ℂ f (Metric.ball 0 5) →
  DifferentiableOn ℂ g (Metric.ball 0 5) → (∀ x ∈ Metric.ball 0 5, ‖f x‖ ≤ 1 ∧ ‖g x‖ ≤ 1) → ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
    ∃ x, ‖x‖ ≤ 1 ∧ ‖f p * g q‖ ^ c ≤ ‖f x * g x‖
def w896348 : Prop := ∀ e > 0, ∃ c : ℕ, ∀ (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (u ψ : L) (δ k₀ ρ m K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → u ≠ 0 → E.w654877 j k₀ u → (∀ x : Fin (δ + 1) → L,
    ∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ ∑ i, j (b i) * x i = 0) → I ≤ homogeneousSubmodule _ ℂ K →
  (K + e).choose e * K ≤ Module.finrank ℂ I * K + ρ * K ^ e → (δ + k₀ + ρ + 2) ^ c ≤ m → m ≤ K →
  (∀ P ∈ I, j.IsIntegralElem (j P * u * ψ ^ m)) → j.IsIntegralElem ψ
def w176990 : Prop := w189009 fun c D X _ t => ∀ Γ Y k B f, w816164 D Γ Y → (X + Y + k + 2) ^ c ≤ B → w380327 D Γ 1 k f →
  (∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
def w117873 : Prop := w139441 fun c D X => ∀ Γ Y k f, w816164 D Γ Y → w380327 D Γ 1 k f → (∀ y, w467740 D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
def w635875 : Prop := ∀ η > 0, w189009 fun c D X y₀ t => ∀ Γ Y k B (f : Fin 2 → w427199 D.n ℚ → w295602 D.n ℝ → ℂ), w816164 D Γ Y →
  (X + Y + k + 2) ^ c ≤ B → (∀ i l, w925012 D B (t i) l → v974137 D l (f i l) ∧ ∀ γ ∈ Γ, ∀ y ∈ w409063 D (w093127 l),
    f i (w277309 γ * l * w277309 γ⁻¹) (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f i l y) →
  (∀ l x, (∀ i, w925012 D B (t i) (l i)) → w783655 D y₀ t η (B ^ c) l x → f 0 (l 0) x = f 1 (l 1) x) →
    ∃ u, w380327 D Γ 1 k u ∧ ∀ i l, w925012 D B (t i) l → Set.EqOn u (f i l) (w409063 D (w093127 l))
def w015360 : Prop := ∀ g, w810138.w143928 fun M => ∃ c : ℕ, ∀ τ ∈ w810138.w499241 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → v413262 B (w810138.w814753 M τ) →
  v413262 ((B + N + 2) ^ c) (w810138.w814753 (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    v413262 ((B + N + 2) ^ c) (Sum.elim (fun i => w810138.w814753 M (w810138.w913766 α τ) i ^ 2)
      fun i => ((w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂).det * w810138.w814753 M τ i ^ 2)
def w433464 : Prop := ∀ g, w810138.w143928 fun M => ∃ c : ℕ, ∀ τ ∈ w810138.w499241 g, ∀ (N : ℕ) (U : Set (w810138.v460876 g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ w810138.w040329 τ * A.map Int.cast = A.map Int.cast * w810138.w040329 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  w810138.w040329 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → v413262 ((N + 2) ^ c) (w810138.w814753 M τ)
def w507837 : Prop := ∀ m, ∃ c r : ℕ, 0 < r ∧ ∀ (β : w427199 m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : w427199 r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
def w075978 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, v699051 D₀ → w472791 D₀ → D₀.v463352 D₀ t₀ → t₀ * t₀ = 1 →
  w651324 D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ c p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ D ι X t Γ Y B α l, v699051 D →
  D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι (fun _ => t₀) (fun _ => t) → w816164 D Γ Y → w300119 D B α → l * α = α * t → ∃ H φ ι' Γ', ∃ j : w295602 H.n ℝ → ℂ,
    w651324 D l H φ (w039537 (α * ι) c₀) ∧ w921278 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ w748115 H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    w816164 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, w277309 γ * φ = φ * w277309 γ' ∧ w277309 γ * l = l * w277309 γ) ∧
    (∀ y ∈ H.X, j y ≠ 0 ∧ ∀ B', (w467740 H B' y → w467740 D ((X + B + B' + 2) ^ c) (w039537 φ y + w039537 (α * ι) c₀)) ∧
      (w467740 D B' (w039537 φ y + w039537 (α * ι) c₀) → w467740 H ((X + B + B' + 2) ^ c) y)) ∧ ∀ k f', w380327 H Γ' 1 (q * k) f' ↔
        H.w750543 f' ∧ ∃ f, w380327 D Γ l (p * k) f ∧ ∀ y ∈ H.X, f' y = j y ^ k * f (w039537 φ y + w039537 (α * ι) c₀)
def w867876 : Prop := w671555 w230289 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∃ fr : Fin 2 → w427199 D.n ℚ → w295602 D.n ℝ → ℂ,
  (∀ B l x, (∀ i, w925012 D B (t i) (l i)) → w783655 D y₀ t τ.2 B l x → v413262 ((X + B + 2) ^ c) fun i => fr i (l i) x) ∧
  ∀ i B l, w925012 D B (t i) l → (∀ y, w039537 l y = y → w467740 D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.w499190 3, v413262 ((X + B + 2) ^ c)
      ![fr i (w277309 γ * l * w277309 γ⁻¹) (v089970 γ y), D.w825404 (v930430 D γ) y ^ τ.1 * fr i l y]) ∧
    ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : w295602 D.n ℝ → Fin r → ℂ,
      Span D (w409063 D (w093127 l)) (w380327 D (D.w499190 M) l (τ.1 * k)) φ ∧ ∀ B', ∀ y, w039537 l y = y → w467740 D B' y →
        v413262 ((X + B + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ y)
def w873392 : Prop := w671555 w230289 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.w387038 M w) z ∧
    ∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → z y ≠ 0 → v413262 ((X + M + w + B + 2) ^ c) (z y)
def w486546 (S : w911996) : Prop := ∀ (D : w063846) M w r (z : w295602 D.n ℝ → Fin r → ℂ) Δ A B, w524132 D → v200799 D M w z Δ →
  Span D D.X (D.w387038 M w) z → w241030 D M (2 * w) A → (∀ y ∈ A, D.sd y = 0 ∧ v413262 B (z y)) → w381933 D M w ((S.C D).θ M) z
def w727806 : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), 0 < k' → v441415 X B k a b → ((∀ i, v441415 X B' k' (b · i) c) → v441415 X (B + k * B') (k * k') a c) ∧
    v441415 X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ v441415 X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, w134706 B' d → v441415 X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, v441415 X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def w624951 : Prop := ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [CharZero K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (π : A) (σ : Type) [DecidableEq σ] (m : ℕ) (T : (σ →₀ ℕ) → L →+ L), Irreducible π → T 0 = AddMonoidHom.id L →
  (∀ ν, ν.degree ≤ m → (∀ f g, T ν (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ν, T p.1 f * T p.2 g) ∧
    ∀ a, IsIntegral A (T ν (algebraMap A L a))) → ∀ f ν, ν.degree ≤ m → IsIntegral A f →
    IsIntegral A ((Module.finrank K L * algebraMap A L π) ^ (2 * ν.degree - 1) * T ν f)
def w999565 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : w063846) (X : ℕ), D.n ≤ n → v699051 D → v699051 D' → |(w825663 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : w063846, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.v463352 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, v699051 p.1 ∧ p.1.n = D.n ∧ w748115 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, w213904 p.1 p.2 t' t → w925012 D' B (t' 0) l' →
      w039537 l' y = y → w467740 D' B y → ∃ l, w925012 p.1 ((X + B + 2) ^ c) (t 0) l ∧ w039537 l (w039537 p.2 y) = w039537 p.2 y ∧
        w467740 p.1 ((X + B + 2) ^ c) (w039537 p.2 y)) ∧ ∃ j, D'.w750543 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, v200799 p.1 M w z Δ →
        (∀ i, D'.w387038 M (e * w) fun y => j y ^ w * z (w039537 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.w387038 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (w039537 p.2 y)
def w926431 (S : w911996) : Prop := ∀ D₀, v782114 D₀ → ∀ n, ∃ (c : ℕ) (r : w063846 → ℕ → ℕ)
  (z : ∀ D M, w295602 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, v200799 D M w (z D M) ((X + 2) ^ c) ∧ w381933 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, w289150 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', v699051 D' → w748115 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ w134706 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.w750543 j ∧ v033979 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (w039537 α y)) (z D' M')
def w851091 : Prop := w476069.w308775 → w476069.w243048 → w476069.w710439 → w476069.w781405 → w476069.w763814 → w476069.w968118 → w260610
def w561035 : Prop := E.w722121 → w476069.w308775 → w476069.w243048 → w476069.w250134 → w476069.w718370 → w476069.w718515 → w260610 → w008321 → w076074
def w141020 : Prop := E.w722121 → w476069.w308775 → w476069.w718515 → w260610 → w076074 → w158966
def w663016 : Prop := w769829 → w024916
def w374584 : Prop := w769829 → w008321 → w412839
def w517311 : Prop := w476069.w334230 → w558388
def w996076 : Prop := w769829 → w412839 → w078078 → w024916 → w278384 → w642604 → w008321 → E.v019152 → w711017
def w481498 : Prop := w769829 → w412839 → w078078 → w558388 → w711017 → w303248
def w181199 : Prop := w769829 → w797037 → w008321 → w024916 → w770704 → w642604 → w117873 ∧ (w158966 → w176990)
def w839908 : Prop := w260610 → w158966 → w797037 → w008321 → w710748 → w770704 → w769829 → w024916 → w278384 → w642604 → w711017 → w303248 → w548262 → w896348 → w635875
def w132696 : Prop := w260610 → w008321 → w769829 → w075978
def w917507 : Prop := w260610 → w015360 → w433464 → w507837 → w075978 → w797037 → w008321 → w769829 → w711017 → w558388 → w117873 → w176990 → w635875 → w577144 → w243048 → w867876
def w529196 : Prop := w260610 → w008321 → w769829 → w176990 → w635875 → w867876 → w577144 → w873392
def w472354 : Prop := w573373 → w701412 → w558388 → ∀ S, w486546 S
def w701477 : Prop := w624951 → w751762
def w424917 : Prop := ∀ S, w303248 → w176990 → w873392 → w486546 S → w275580 S → w727806 → w111948 → w831040 → w957857 → w411425 → w999565 → w926431 S

end w581521.w926680
