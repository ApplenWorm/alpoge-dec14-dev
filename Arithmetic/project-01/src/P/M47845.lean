import P.M47911
import P.M21339
import P.M58780
import P.M65323
set_option autoImplicit false
noncomputable section
namespace w581521.w964983
open Matrix Complex Filter Topology Metric
open w810138 (w478944 ex)
open w810138.w468798 (v017302 w927159 w906474 w069117 w073487)

section
variable (D : w063846)
def v930430 (γ : w473129 D.n) : w427199 D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def w379299 (g : w427199 D.n ℝ) : Prop := N.v298013 D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def w595371 (x : w295602 D.n ℝ) : w427199 D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def v376252 (y : w295602 D.n ℝ) : ℝ := ‖D.w825404 (w595371 D y) y‖
def w488775 (k : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * v376252 D y ^ k ≤ C
def v276258 (γ : w473129 D.n) (k : ℕ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : ℂ := f (v089970 γ y) / D.w825404 (v930430 D γ) y ^ k
def w854751 (k : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop := ∀ (a : D.w498032), ∀ x ∈ D.X, ∀ j (y : ℝ → w295602 D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.w062698 (a.w366591 (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.w825404 (D.e2 (a.w366591 (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def w135607 (a : D.w498032) (k : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.w062698 (a.w366591 z) x y → ε * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ^ k ≤ ‖f y‖
structure w653137 (a : D.w498032) (x h : w295602 D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  w881442 : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  w692204 : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => w729349 (w684624 (a.N j)))
end

def w731612 : Prop := ∀ D : w063846,
  (∀ g, N.v298013 D g → ∀ x ∈ D.X, ∀ y, N.w165337 D g x y → D.w825404 g x ≠ 0 ∧ (∀ g', D.w825404 (g' * g) x = D.w825404 g' y * D.w825404 g x) ∧
    v376252 D y * ‖D.w825404 g x‖ ^ 2 = ‖D.w825404 (w595371 D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, w379299 D g → w379299 D g⁻¹ ∧ ∀ y ∈ D.X, N.w165337 D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, w323984 D.L D.y₀ γ → w379299 D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → v376252 D x * v376252 D y < ‖D.w825404 (w595371 D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < v376252 D y ∧ v376252 D y ≤ 1 ∧ ‖y‖ * v376252 D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * v376252 D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, w379299 D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def w615300 : Prop := ∀ (D : w063846) (β : ℂ → w295602 D.n ℝ), Set.MapsTo β v017302 D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) v017302 → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ v017302, ‖β u‖ ≤ C * w927159 u ^ c
def w930604 : Prop := ∀ (D : w063846) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (w295602 D.n ℝ)), 0 < c → D.w496948 U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.v460018 U y₁ ∧ D.v035323 P c y) → ∃ (a b : D.w498032) (x₀ h : w295602 D.n ℝ), w653137 b x₀ h ∧
    (∀ j, w684624 (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ w729349 (w684624 (a.N j)) = w729349 (w684624 (a.N j))) ∧ a.K ⊆ D.v460018 U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.v460018 U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.w062698 (a.w366591 fun j => I * t j) x y
def w067304 : Prop := ∀ (D : w063846) (a : D.w498032) U x₀, D.w496948 U x₀ → (∀ j, w684624 (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → w295602 D.n ℂ),
  a.m + k = D.w457948 U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.v460018 U x₀ → D.w062698 (a.w366591 z) x y → y ∈ D.v460018 U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.v460018 U x₀] x₀, ∃ p ∈ O,
    N.w165337 D (D.e2 (a.w366591 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def w418758 : Prop := ∀ (D : w063846) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : w427199 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.w825404 g y ≠ 0) ∧ ∀ f ∈ D.w414667, ∃ E : ℕ → w295602 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.w387038 M k (E k) ∧ w488775 D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.w499190 M => f (v089970 γ.1 y) / D.w825404 (g * v930430 D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.w825404 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.w499190 M, v089970 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (v376252 D y * v376252 D y₁) ^ k) atTop (𝓝 0)
def w658972 : Prop := ∀ (D : w063846) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : w295602 D.n ℝ → w427199 D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.w414667) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.v132842 y) * G y * D.v132842 D.y₀ = 0 ∧
    ∀ γ ∈ D.w499190 M, G (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k • (v930430 D γ * G y)
def w240711 : Prop := ∀ (D : w063846) (ι : Type) (g : ι → w427199 D.n ℂ) (f : ι → w295602 D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.w750543 (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.w825404 (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.w825404 (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.w825404 (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.w825404 (g i) y ^ k) ∈ D.w414667 ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.w825404 (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.w825404 (g i) y ^ k‖ ≤ ε
def w826153 : Prop := ∀ (D : w063846) (b : D.w498032) x₀ h, w653137 b x₀ h → ∃ (g : w427199 D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.v132842 D.y₀ * g * D.e2 (b.w366591 z) = D.v132842 D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, w323984 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.w825404 (g * v930430 D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, w323984 D.L D.y₀ γ ∧ (φ = fun x => D.w825404 (g * v930430 D γ) x.1) ∧ ‖D.w825404 (g * v930430 D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def w412839 : Prop := ∀ (D : w063846) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.w496948 U y₁ → ∃ 𝒞 : Set D.w498032, 𝒞.Finite ∧
  (∀ y ∈ D.v460018 U y₁, D.v035323 P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.v460018 U y₁ ∧ (∀ j, w684624 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.w387038 M k f ∧ w135607 a k f
def w388141 : Prop := ∀ D : w063846, (∃ 𝓜 : Subalgebra ℂ (w295602 D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.w414667) ∧ (∀ g, D.w825404 g ∈ D.w414667) ∧
  ∀ γ k f, w323984 D.L D.y₀ γ → (f ∈ D.w414667 → v276258 D γ k f ∈ D.w414667) ∧ (∀ M, D.w387038 M k f → D.w387038 M k (v276258 D γ k f)) ∧
    (w488775 D k f → w488775 D k (v276258 D γ k f))
def w383603 : Prop := ∀ (D : w063846) (M : ℕ) (a : D.w498032) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.w062698 (a.w366591 z) x y) ∧
  ∀ k f, D.w387038 M k f → ∃ Θ : (Fin a.m → ℂ) × w295602 D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.w062698 (a.w366591 z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.w825404 (D.e2 (a.w366591 z)) x ^ k = f y) ∧
    (w854751 D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def w671498 : Prop := ∀ (D : w063846) k f, 0 < k → w488775 D k f → w854751 D k f

end w581521.w964983
