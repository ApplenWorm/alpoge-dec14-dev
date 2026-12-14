import P.M91625
import P.M47845

set_option autoImplicit false
noncomputable section
namespace w581521.W
open Matrix Complex Filter Topology
open w581521.w964983 (w379299 v376252)
variable (D : w063846)

def w997872 : Set (w427199 D.n ℝ) := connectedComponentIn {g | w379299 D g} 1
def w225675 (k : ℕ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : ℝ := ‖f y‖ * √(v376252 D y ^ k)
def w056596 (r : ℝ) (x y : w295602 D.n ℝ) : Prop := x ∈ D.X ∧ (x - y) ⬝ᵥ D.w569409 y *ᵥ (x - y) ≤ r ^ 2
def w409063 (t : w427199 D.n ℝ) : Set (w295602 D.n ℝ) := {y ∈ D.X | t *ᵥ y = y}
def w625294 (r : ℝ) (h t t' : w427199 D.n ℝ) : Prop := ∃ u ∈ w997872 D, (∀ i j, |(u - 1) i j| ≤ r) ∧ t' * (h * u) = h * u * t
structure w261951 (t : Fin 2 → w427199 D.n ℝ) (Ω : Set (w295602 D.n ℝ)) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (l : ι → w427199 D.n ℝ)
    (K : ι → ι → Set (w295602 D.n ℝ)) : Prop where
  cls : ∀ a, ∀ y ∈ w409063 D (l a), ∃ h ∈ w997872 D, h *ᵥ D.y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ w997872 D, h *ᵥ D.y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ w625294 D r h (t i) (l a)
  w442782 : ∀ h ∈ w997872 D, h *ᵥ D.y₀ ∈ Ω → ∀ a b, s a = 0 → s b = 1 → w625294 D η h (t 0) (l a) → w625294 D η h (t 1) (l b) →
    ∀ x ∈ w409063 D (l a) ∩ w409063 D (l b), w056596 D η x (h *ᵥ D.y₀) → ∃ x' ∈ K a b, w056596 D r x' x
  sub : ∀ a b, K a b ⊆ w409063 D (l a) ∩ w409063 D (l b)
def w710748 : Prop := ∀ (D : w063846) (t : Fin 2 → w427199 D.n ℝ) (η : ℝ), (∀ i, w379299 D (t i) ∧ t i * t i = 1 ∧ t i *ᵥ D.y₀ = D.y₀) →
  (∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0) → 0 < η → ∃ c : ℕ, ∀ k, c ≤ k → ∀ (Γ : Subgroup (GL (Fin D.n) ℝ)) Ω
    (ι : Type) [MulAction Γ ι] s l K (f : ι → w295602 D.n ℝ → ℂ), w261951 D t Ω η (1 / k) s l K →
    (∀ γ ∈ Γ, γ.1 ∈ w997872 D ∧ (∀ y ∈ Ω, γ.1 *ᵥ y ∈ Ω) ∧ ∀ y ∈ D.X, γ.1 *ᵥ y = y → γ = 1) →
    (∀ r, {γ ∈ Γ | w056596 D r (γ.1 *ᵥ D.y₀) D.y₀}.Finite) →
    (∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * γ.1.1 = γ.1.1 * l a ∧
      ∀ y ∈ w409063 D (l a), f (γ • a) (γ.1.1 *ᵥ y) = D.w825404 (γ.1.1.map ofReal) y ^ k * f a y) →
    (∀ a, D.w750543 (f a) ∧ ∀ y ∈ w409063 D (l a), w225675 D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∃ u, D.w750543 u ∧ (∀ y ∈ D.X, w225675 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (γ.1 *ᵥ y) = D.w825404 (γ.1.map ofReal) y ^ k * u y) ∧
      ∀ a, ∀ y ∈ w409063 D (l a), (∀ x, w056596 D 1 x y → x ∈ Ω) → w225675 D k (u - f a) y ≤ 1 / 2
def w770704 : Prop := ∀ n, ∃ c : ℕ, ∀ D : w063846, D.n ≤ n → ∀ t k f (r : ℝ), w379299 D t → t * t = 1 → D.w750543 f → 0 < k → 0 ≤ r →
  (∀ y ∈ w409063 D t, w225675 D k f y ≤ 1) → ∀ x ∈ w409063 D t, ∀ y ∈ w409063 D t, w056596 D r x y → |w225675 D k f x - w225675 D k f y| ≤ c * k * r
def w945785 (D' : w063846) (g : Matrix (Fin D'.n) (Fin D.n) ℝ) : Prop := g.rank = D.n ∧ D.n = D'.n ∧
  (∀ x, g * ad D.L ℝ x = ad D'.L ℝ (g *ᵥ x) * g) ∧ g *ᵥ D.y₀ ∈ D'.X
def w158966 : Prop := ∀ D₀ m ρ ψ a z t₀ e, v699051 D₀ → Pair D₀ m ρ ψ a z t₀ e → w076074 D₀ → ∀ n,
  ∃ 𝓜 : Finset (Σ D₁ : w063846, Fin 2 → w427199 D₁.n ℝ), (∀ p ∈ 𝓜, (∀ i, w379299 p.1 (p.2 i) ∧ p.2 i * p.2 i = 1 ∧ p.2 i *ᵥ p.1.y₀ = p.1.y₀) ∧
    ∀ v ∈ p.1.pp p.1.y₀, (∀ i, p.2 i *ᵥ v = -v) → v = 0) ∧ ∃ c : ℕ, ∀ D ι X, v699051 D → D.n ≤ n → w748115 D₀ D ι X X →
    ∃ p ∈ 𝓜, ∃ (g : Matrix _ _ ℝ) (t : Fin 2 → w427199 D.n ℚ), w945785 p.1 D g ∧
      (∀ i, t i * ι = ι * t₀ i ∧ (∀ ω ∈ w137743 D, ω * t i = t i * ω) ∧ w093127 (t i) * g = g * p.2 i) ∧ ∀ Z : ℕ, 0 < Z →
      ∃ l : {q : Fin 2 × w427199 D.n ℚ // w921278 ((X + Z + 2) ^ c) q.2 ∧ ∃ α, D.v463352 D α ∧ w093127 α ∈ w997872 D ∧ q.2 * α = α * t q.1} → _,
        (∀ q, w093127 q.1.2 * g = g * l q) ∧ w261951 p.1 p.2 {y ∈ p.1.X | w739545 D Z (g *ᵥ y)} 1 (1 / Z) (fun q => q.1.1) l
          fun q q' => {y ∈ w409063 p.1 (l q) ∩ w409063 p.1 (l q') | D.sd (g *ᵥ y) = 0 ∧ ∃ N ≤ (X + Z + 2) ^ c ^ 2, D.w632472 (g *ᵥ y) N}
def w024916 : Prop := ∀ n, ∃ c : ℕ, ∀ D : w063846, D.n ≤ n → v699051 D → ∀ (t : w427199 D.n ℚ) (B k κ : ℕ) f, D.v463352 D t → t * t = 1 →
  w921278 B t → |(w825663 D.L ℤ).det| ≤ B → 0 < k → D.w750543 f → (∀ y ∈ w409063 D (w093127 t), w225675 D k f y ≤ 1 ∧ ∀ γ ∈ D.w499190 B,
    γ.1.map Int.cast * t = t * γ.1.map Int.cast → f (v089970 γ y) = D.w825404 (γ.1.map Int.cast) y ^ k * f y) →
  ∀ y ∈ w409063 D (w093127 t), ¬ w739545 D ((B + k + κ + 2) ^ c) y → w225675 D k f y ≤ Real.exp (-κ)
def w278384 : Prop := ∀ (D₁ : w063846) (t₁ : w427199 D₁.n ℝ) (P : w427199 D₁.n ℝ), w379299 D₁ t₁ → t₁ * t₁ = 1 → t₁ *ᵥ D₁.y₀ = D₁.y₀ →
  (∀ W : Submodule ℝ (w295602 D₁.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D₁.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₁.pp D₁.y₀, t₁ *ᵥ v = v → ad D₁.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P ≠ 0 → P * P = P →
  (∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) → ∃ c : ℕ, ∀ (D : w063846) g (X Z k : ℕ) f, v699051 D → w945785 D₁ D g →
    (∀ ω : w427199 D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (w093127 '' w137743 D)) → |(w825663 D.L ℤ).det| ≤ X → 0 < k → D₁.w750543 f →
    (∀ y ∈ w409063 D₁ t₁, w225675 D₁ k f y ≤ 1) → ∀ x ∈ w409063 D₁ t₁, w739545 D Z (g *ᵥ x) →
      ∃ y ∈ w409063 D₁ t₁, w739545 D ((X + 2) ^ c) (g *ᵥ y) ∧ w225675 D₁ k f x ≤ (X + Z + 2) ^ (c * k) * w225675 D₁ k f y
def v413262 {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w134706 B (s * x i)
def w925012 (B : ℕ) (t l : w427199 D.n ℚ) : Prop := w921278 B l ∧ ∃ α, D.v463352 D α ∧ w093127 α ∈ w997872 D ∧ l * α = α * t
def w467740 (B : ℕ) (y : w295602 D.n ℝ) : Prop := w739545 D B y ∧ D.sd y = 0 ∧ ∃ N ≤ B, D.w632472 y N
def w213904 {D₀ : w063846} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (t₀ : Fin 2 → w427199 D₀.n ℚ) (t : Fin 2 → w427199 D.n ℚ) : Prop :=
  ∀ i, t i * ι = ι * t₀ i ∧ ∀ ω ∈ w137743 D, ω * t i = t i * ω
def w867876 : Prop := ∀ D₀ m ρ ψ a z t₀ e, v699051 D₀ → Pair D₀ m ρ ψ a z t₀ e → ∀ n, ∃ c w : ℕ, 0 < w ∧ ∀ D ι X t, v699051 D → D.n ≤ n →
  w748115 D₀ D ι X X → w213904 D ι t₀ t → ∃ fr : Fin 2 → w427199 D.n ℚ → w295602 D.n ℝ → ℂ,
    (∀ (D₁ : w063846) g (t₁ : Fin 2 → w427199 D₁.n ℝ), w945785 D₁ D g → (∀ i, w093127 (t i) * g = g * t₁ i) → g *ᵥ D₁.y₀ = w039537 ι D₀.y₀ → ∃ η > 0,
      ∀ B h (l : Fin 2 → w427199 D.n ℚ) (l₁ : Fin 2 → w427199 D₁.n ℝ) y,
      h ∈ w997872 D₁ → (∀ i, w925012 D B (t i) (l i) ∧ w093127 (l i) * g = g * l₁ i ∧ w625294 D₁ η h (t₁ i) (l₁ i) ∧ w039537 (l i) y = y) → w467740 D B y →
        v413262 ((X + B + 2) ^ c) fun i => fr i (l i) y) ∧
    ∀ i B l, w925012 D B (t i) l → (∀ y, w039537 l y = y → w467740 D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.w499190 3, v413262 ((X + B + 2) ^ c)
        ![fr i (γ.1.map Int.cast * l * γ⁻¹.1.map Int.cast) (v089970 γ y), D.w825404 (γ.1.map Int.cast) y ^ w * fr i l y]) ∧
      ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : Fin r → w295602 D.n ℝ → ℂ,
        (∀ f, (D.w750543 f ∧ (∃ (C : ℝ) (j : ℕ), ∀ y ∈ w409063 D (w093127 l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) ∧ ∀ γ ∈ D.w499190 M,
          γ.1.map Int.cast * l = l * γ.1.map Int.cast → ∀ y ∈ w409063 D (w093127 l),
            f (v089970 γ y) = D.w825404 (γ.1.map Int.cast) y ^ (w * k) * f y) ↔
          D.w750543 f ∧ ∃ f' ∈ Submodule.span ℂ (Set.range φ), Set.EqOn f f' (w409063 D (w093127 l))) ∧
        ∀ B', B ≤ B' → ∀ y, w039537 l y = y → w467740 D B' y →
          v413262 ((X + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ · y)
def w644116 : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : w063846) (X M : ℕ), D.n ≤ n → v699051 D → |(w825663 D.L ℤ).det| ≤ X → 0 < M → 3 ∣ M →
  M ≤ X → ∃ w r, 0 < w ∧ w₀ ∣ w ∧ w + r ≤ (X + 2) ^ c ∧ ∃ z : w295602 D.n ℝ → Fin r → ℂ,
    (∀ f, D.w387038 M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
    (∀ y ∈ D.X, ∀ y' ∈ D.X, w810138.w478944 (z y) (z y') → ∃ γ ∈ D.w499190 M, y' = v089970 γ y) ∧
    (∀ y, D.w676963 y → ∀ s : ℂ, (∀ i, deriv (fun t => z (y t) i) 0 = s * z (y 0) i) →
      ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0) ∧ ∀ k, (∀ f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) ∧
      ∀ (j : ℕ) (f : Fin j → w295602 D.n ℝ → ℂ), (∀ i, D.w387038 M (w * k) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
        j ≤ (X + 2) ^ c * (k + 1) ^ w293545 D.L D.y₀
def w873392 (S : w911996) : Prop := ∀ D₀ m ρ ψ a z t₀ e, v699051 D₀ → Pair D₀ m ρ ψ a z t₀ e → w076074 D₀ → ∀ n, ∃ c w₀ : ℕ, 0 < w₀ ∧
  ∀ D ι X t M w, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι t₀ t → 0 < M → 3 ∣ M → 0 < w → w₀ ∣ w → (∃ f, D.w387038 M w f ∧
    ∃ y ∈ D.X, f y ≠ 0) → ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ), w381933 D M w ((S.C D).θ M) z ∧
      LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
      (∀ B l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → z y ≠ 0 → v413262 ((X + M + w + B + 2) ^ c) (z y)) ∧
      ∀ k f, D.w387038 M k f → (∀ l y, w925012 D ((X + M + k + 2) ^ c) (t 0) l → w039537 l y = y → w467740 D ((X + M + k + 2) ^ c) y → f y = 0) →
        ∀ y ∈ D.X, f y = 0

end w581521.W
