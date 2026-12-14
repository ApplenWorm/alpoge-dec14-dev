import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

def w142498 {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

section w738162
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def w292380 (f : E → ℝ) (y v : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) y v v + fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)) / 4

def v809484 (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v - I * fderiv ℝ g y (I • v)) / 2

def w117638 (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v + I * fderiv ℝ g y (I • v)) / 2

def w668776 (Ω : Set E) (w : E → ℝ) : Prop :=
  UpperSemicontinuousOn w Ω ∧ ∀ y ∈ Ω, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ w z

def w735272 (Ω : Set E) (w : E → ℝ) : Prop := w668776 Ω w ∧ ∀ y v : E,
  (∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) → w y ≤ Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1

def w871701 (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → ∀ v, 0 ≤ w292380 ψ y v

def w737356 (Ω : Set E) : Prop := IsOpen Ω ∧ ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ Ω ∧
  (∀ y ∈ Ω, ∀ v, 0 ≤ w292380 ρ y v) ∧ ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}

end w738162

abbrev v506607 (n : ℕ) : Type := Fin n → ℂ

variable {n : ℕ}

def w984732 (j : Fin n) : v506607 n := Pi.single j 1

def w665217 (f : v506607 n → ℝ) (y : v506607 n) : ℝ := ∑ j, w292380 f y (w984732 j)

def w214759 (c : ℝ) (f : v506607 n → ℝ) (y : v506607 n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 → (n : ℝ) ≤ ∑ j, w292380 f y (M j)

def w171915 (Ω : Set (v506607 n)) (c : ℝ) (w : v506607 n → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : v506607 n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → w214759 c ψ y

def w163219 (ρ : v506607 n → ℝ) : Prop := ContDiff ℝ ∞ ρ ∧ (∀ ζ, 0 ≤ ρ ζ) ∧ tsupport ρ ⊆ ball 0 1 ∧
  ∫ ζ, ρ ζ = 1 ∧ ∀ (c : ℂ) (ζ : v506607 n), ‖c‖ = 1 → ρ (c • ζ) = ρ ζ

def w314126 (ρ : v506607 n → ℝ) (s : ℝ) (w : v506607 n → ℝ) (y : v506607 n) : ℝ := ∫ ζ, ρ ζ * w (y + s • ζ)

def v296260 (Ω : Set (v506607 n)) (f w : v506607 n → ℝ) : ENNReal := ∫⁻ y in Ω, ENNReal.ofReal (f y * Real.exp (-w y))

def w553128 (Ω : Set (v506607 n)) (θ : v506607 n → ℂ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω

def w566298 : Prop :=
  (∀ (n : ℕ) (f : v506607 n → ℝ) (y : v506607 n), ContDiffAt ℝ 2 f y → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
    ∀ v, w292380 f y v = (star v ⬝ᵥ H.mulVec v).re) ∧
  (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E), ContDiffAt ℝ 2 f (g y) → AnalyticAt ℂ g y →
      w292380 (f ∘ g) y v = w292380 f (g y) (fderiv ℂ g y v)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ) (f : E → ℝ) (y v : E), ContDiffAt ℝ 2 f y →
    ContDiffAt ℝ 2 χ (f y) → w292380 (χ ∘ f) y v =
      deriv χ (f y) * w292380 f y v + deriv (deriv χ) (f y) * ‖v809484 (fun z => (f z : ℂ)) y v‖ ^ 2) ∧
  ∀ (n : ℕ) (y v : v506607 n), w292380 w142498 y v = w142498 v ∧ v809484 (fun z => (w142498 z : ℂ)) y v = star y ⬝ᵥ v

def w010338 : Prop :=
  (∀ u : ℂ → ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) → Real.circleAverage u 0 1 - u 0 =
    ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * w292380 u z 1) ∧
  ∀ g : ℂ → ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) →
    ∫ z in ball (0 : ℂ) 1, w117638 g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1

def w316825 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)), IsOpen Ω →
  (∀ h : v506607 n → ℂ, DifferentiableOn ℂ h Ω → AnalyticOnNhd ℂ h Ω ∧ ∀ y s, 0 < s → ball y s ⊆ Ω →
    ENNReal.ofReal (‖h y‖ ^ 2) * volume (ball y s) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖h z‖ ^ 2)) ∧
  ∀ h : ℕ → v506607 n → ℂ, (∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧
    ∀ z ∈ ball y s, ‖h k z‖ ≤ b) → ∃ (g : v506607 n → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k => h (σ k)) g atTop Ω

def w743135 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)) (w : v506607 n → ℝ), IsOpen Ω → w668776 Ω w →
  (w871701 Ω w ↔ w735272 Ω w)

def w225407 : Prop := ∀ n : ℕ, (∃ ρ : v506607 n → ℝ, w163219 ρ) ∧ ∀ (Ω : Set (v506607 n)) (w ρ : v506607 n → ℝ),
  IsOpen Ω → w735272 Ω w → w163219 ρ → (∀ y ∈ Ω, Tendsto (fun s => w314126 ρ s w y) (𝓝[>] 0) (𝓝 (w y))) ∧
    ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → ContDiffAt ℝ ∞ (w314126 ρ s w) y ∧ w y ≤ w314126 ρ s w y ∧
      ∀ v, 0 ≤ w292380 (w314126 ρ s w) y v

def w187975 : Prop := ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ),
  UpperSemicontinuousOn w (closedBall 0 1) → (∀ y ∈ closedBall 0 1, b ≤ w y) →
  (∀ y ∈ ball 0 1, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
    0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
  w 0 ≤ ⨍ y in ball 0 1, w y

def w556391 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)) (w ρ : v506607 n → ℝ) (c : ℝ), IsOpen Ω → w668776 Ω w →
  w171915 Ω c w → w163219 ρ → ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → w214759 c (w314126 ρ s w) y

def w923637 : Prop := ∀ (n : ℕ) (f : v506607 n → ℝ) (y : v506607 n) (c : ℝ), 0 < c → ContDiffAt ℝ 2 f y →
  w214759 c f y → (∀ v, 0 ≤ w292380 f y v ∧ w292380 f y v ≤ w665217 f y * w142498 v) ∧
    ∀ Λ, w665217 f y ≤ Λ → ∀ v, c / Λ ^ (n - 1) * w142498 v ≤ w292380 f y v

def w798252 : Prop := ∀ (n : ℕ) (y₀ : v506607 n) (r b : ℝ) (w ρ : v506607 n → ℝ), 0 < r → w735272 (ball y₀ r) w →
  (∀ y ∈ ball y₀ r, |w y| ≤ b) → w163219 ρ → ∃ Λ, volume {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    w314126 ρ s w y ≤ w y + Λ * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), w665217 (w314126 ρ s w) z ≤ Λ} ≠ 0

def w922343 : Prop := ∀ n : ℕ, ∃ κ > 0, ∃ C : NNReal, ∀ k : v506607 n → ℝ, w735272 (ball 0 4) k →
  (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 → v296260 (ball 0 1) 1 k ≤ C

def w764855 : Prop := ∀ (n : ℕ) (φ : v506607 n → ℝ) (α : Fin n → v506607 n → ℂ), ContDiff ℝ ∞ φ →
  (∀ j, w553128 univ (α j)) → ∫ y, w292380 φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖w117638 (α k) y (w984732 j) - w117638 (α j) y (w984732 k)‖ ^ 2) / 2) * Real.exp (-φ y)

def w095509 : Prop := ∀ (n : ℕ) (φ : v506607 n → ℝ) (α : Fin n → v506607 n → ℂ) (β : v506607 n → ℂ)
  (γ : Fin n → Fin n → v506607 n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → (∀ j, MemLp (α j) 2) → MemLp β 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α j y = 0 ∧ ∀ k, γ j k y = 0) →
  (∀ θ, w553128 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * v809484 θ y (w984732 j) ∧ ∀ j k,
    ∫ y, γ j k y * θ y = -∫ y, (α k y * w117638 θ y (w984732 j) - α j y * w117638 θ y (w984732 k))) →
  ∫ y, w292380 φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖β y - ∑ j, v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) *
      Real.exp (-φ y)

def w823998 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)) (u : v506607 n → ℂ), IsOpen Ω → LocallyIntegrableOn u Ω →
  (∀ θ, w553128 Ω θ → ∀ j, ∫ y in Ω, u y * w117638 θ y (w984732 j) = 0) →
    ∃ h, DifferentiableOn ℂ h Ω ∧ u =ᵐ[volume.restrict Ω] h

def w557413 (Ω : Set (v506607 n)) (g : v506607 n → ℂ) (F φ : v506607 n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧ ContinuousOn F Ω ∧
    ∀ y ∈ Ω, 0 ≤ F y ∧ ∀ v, 0 ≤ w292380 φ y v ∧ ‖w117638 g y v‖ ^ 2 ≤ F y * w292380 φ y v

def w488730 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)) (g : v506607 n → ℂ) (F φ₀ φ ψ : v506607 n → ℝ), IsOpen Ω →
  w557413 Ω g F φ₀ → ContDiffOn ℝ ∞ φ Ω → ContDiffOn ℝ ∞ ψ Ω →
  (∀ y ∈ Ω, ∀ v, w292380 φ₀ y v + 2 * w142498 (fun j => v809484 (fun z => (ψ z : ℂ)) y (w984732 j)) * w142498 v ≤ w292380 φ y v) →
  (∃ (η : ℕ → v506607 n → ℝ) (b : ℝ), (∀ k, w553128 Ω fun z => (η k z : ℂ)) ∧ (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧
    ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧ ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1) →
  v296260 Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) < ⊤ → v296260 Ω (fun y => w142498 fun j => w117638 g y (w984732 j)) (φ - ψ) < ⊤ →
  ∃ h, DifferentiableOn ℂ h Ω ∧ v296260 Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) ≤ 2 * v296260 Ω F (φ - 2 • ψ)

def w692617 : Prop := ∀ (n : ℕ) (Ω Q : Set (v506607 n)) (g : v506607 n → ℂ) (F φ : v506607 n → ℝ),
  w737356 Ω → IsCompact Q → Q ⊆ Ω → w557413 Ω g F φ →
    ∃ h, DifferentiableOn ℂ h (interior Q) ∧ v296260 (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ ≤ 2 * v296260 Ω F φ

def w487251 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)) (g : v506607 n → ℂ) (F φ w : v506607 n → ℝ),
  w737356 Ω → w735272 Ω w → w557413 Ω g F φ →
    ∃ h, DifferentiableOn ℂ h Ω ∧ v296260 Ω (fun y => ‖g y - h y‖ ^ 2) (w + φ) ≤ 2 * v296260 Ω F (w + φ)

def w940238 : Prop := ∀ n : ℕ, ∃ C, ∀ (v : v506607 n → ℝ) (Λ : ℝ), ContDiffOn ℝ ∞ v (ball 0 3) →
  (∀ y ∈ ball 0 3, ∀ u, |w292380 v y u| ≤ Λ * w142498 u) → ∃ P : v506607 n → ℂ, ContDiffOn ℝ ∞ P (ball 0 1) ∧
    ∀ y ∈ ball (0 : v506607 n) 1, |(P y).re - v y| ≤ C * Λ * ‖y‖ ^ 2 ∧ ∀ u, ‖w117638 P y u‖ ≤ C * Λ * ‖y‖ * ‖u‖

def w203529 : Prop := ∀ (n : ℕ) (l Λ : ℝ), 0 < n → 0 < l → ∃ C, ∀ R ≥ (3 : ℝ), ∀ v : v506607 n → ℝ,
  ContDiffOn ℝ ∞ v (ball 0 R) → (∀ y ∈ ball 0 R, ∀ u, l * w142498 u ≤ w292380 v y u ∧ w292380 v y u ≤ Λ * w142498 u) →
    ∃ h : v506607 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ v296260 (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
      ∀ y ∈ ball (0 : v506607 n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2)

def w857555 : Prop := ∀ (n : ℕ) (G : Set (v506607 n)), volume G ≠ 0 → ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∃ (k : ℕ) (y : Fin k → v506607 n), c ≤ k * s ^ (2 * n) ∧ (∀ i, y i ∈ G) ∧
    (Pairwise fun i j => Disjoint (ball (y i) s) (ball (y j) s)) ∧
      ∀ i, ∀ z ∈ ball (y i) s, ∃ a ∈ G, dist z a < ε * s

def w304356 (U : Set (v506607 n)) (w ψ : v506607 n → ℝ) : Prop :=
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (g : Fin k → v506607 n → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, w553128 U (g i) ∧ ∃ y ∈ U, ∀ z ∈ tsupport (g i), τ * m * ‖z - y‖ ^ 2 ≤ 1) ∧
    (Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ i, C * v296260 U (fun y => w142498 fun j => w117638 (g i) y (w984732 j)) ((m : ℝ) • (w + τ • ψ)) <
        ENNReal.ofReal (τ * m) * v296260 U (fun y => ‖g i y‖ ^ 2) ((m : ℝ) • (w + τ • ψ))

def w347117 : Prop := ∀ (n : ℕ) (y₀ : v506607 n) (r b c : ℝ) (w : v506607 n → ℝ), 0 < n → 0 < r → 0 < c →
  w668776 (ball y₀ r) w → (∀ y ∈ ball y₀ r, |w y| ≤ b) → w171915 (ball y₀ r) c w → w304356 (ball y₀ r) w 0

def w716172 : Prop := ∀ (n : ℕ) (y₀ : v506607 n) (r : ℝ) (w ψ : v506607 n → ℝ), ContDiff ℝ ∞ ψ →
  w304356 (ball y₀ r) w 0 → w304356 (ball y₀ r) w ψ

end w439130.w772194
