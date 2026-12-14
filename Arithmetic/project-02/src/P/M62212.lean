import P.M23568

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace w439130.w705092.v651840
open w772194 (v506607 w142498 w292380 v809484 w117638 w984732 w553128 w737356)

variable {n : ℕ}

def v908891 (v a : v506607 n) : ℂ := ∑ j, v j * conj (a j)

def w302613 (f : v506607 n → ℝ) (y v : v506607 n) : ℂ := v809484 (fun z => (f z : ℂ)) y v

def w466165 (g : v506607 n → ℂ) (y : v506607 n) : v506607 n := fun j => w117638 g y (w984732 j)

def w783253 (a : v506607 n → v506607 n) (y : v506607 n) : ℂ := ∑ j, v809484 (fun z => a z j) y (w984732 j)

def w670651 (O : Set (v506607 n)) (τ : v506607 n → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ O ∧ ∀ y, 0 ≤ τ y

def w957999 (O : Set (v506607 n)) (α : v506607 n → v506607 n) (γ : Fin n → Fin n → v506607 n → ℂ) : Prop :=
  ∀ θ, w553128 O θ → ∀ j k,
    ∫ y in O, γ j k y * θ y = -∫ y in O, (α y k * w117638 θ y (w984732 j) - α y j * w117638 θ y (w984732 k))

def w376660 (O : Set (v506607 n)) (a : v506607 n → v506607 n) (b : v506607 n → ℂ) : Prop :=
  ∀ θ, w553128 O θ → ∫ y in O, b y * θ y = -∫ y in O, ∑ j, a y j * v809484 θ y (w984732 j)

def w306520 (O : Set (v506607 n)) (u : v506607 n → ℂ) (v : v506607 n → v506607 n) : Prop :=
  LocallyIntegrableOn u O ∧ ∀ θ, w553128 O θ → ∀ j, ∫ y in O, u y * w117638 θ y (w984732 j) = -∫ y in O, v y j * θ y

def w316019 (τ φ : v506607 n → ℝ) (y a : v506607 n) (b : ℂ) : ℝ :=
  (τ y * w292380 φ y a - w292380 τ y a) * Real.exp (-φ y) - τ y * ‖b‖ ^ 2 * Real.exp (φ y) - 2 * (b * conj (w302613 τ y a)).re

def w282760 (a z : v506607 (n + 1)) : ℂ := z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)

def v602423 (a : v506607 (n + 1)) (η : v506607 n) : v506607 (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η

structure v825168 : Prop where
  coords : ∀ (n : ℕ) (g : v506607 n → ℂ) (y v : v506607 n),
    v809484 g y v = ∑ j, v j * v809484 g y (w984732 j) ∧ w117638 g y v = v908891 (w466165 g y) v
  star : ∀ (n : ℕ) (g : v506607 n → ℂ) (y v : v506607 n),
    v809484 (fun z => conj (g z)) y v = conj (w117638 g y v) ∧ w117638 (fun z => conj (g z)) y v = conj (v809484 g y v)
  ring : ∀ (n : ℕ) (f g : v506607 n → ℂ) (y v : v506607 n), DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
    v809484 (fun z => f z + g z) y v = v809484 f y v + v809484 g y v ∧ w117638 (fun z => f z + g z) y v = w117638 f y v + w117638 g y v ∧
    v809484 (fun z => f z - g z) y v = v809484 f y v - v809484 g y v ∧ w117638 (fun z => f z - g z) y v = w117638 f y v - w117638 g y v ∧
    v809484 (fun z => f z * g z) y v = f y * v809484 g y v + v809484 f y v * g y ∧
    w117638 (fun z => f z * g z) y v = f y * w117638 g y v + w117638 f y v * g y
  w499379 : ∀ (n : ℕ) (g : v506607 n → ℂ) (y : v506607 n), DifferentiableAt ℝ g y → (DifferentiableAt ℂ g y ↔ w466165 g y = 0)
  chain : ∀ (n : ℕ) (h : ℂ → ℂ) (l : v506607 n → ℂ) (y v : v506607 n), DifferentiableAt ℝ h (l y) →
    DifferentiableAt ℂ l y → w117638 (fun z => h (l z)) y v = w117638 h (l y) 1 * conj (fderiv ℂ l y v)
  real : ∀ (n : ℕ) (χ : ℝ → ℝ) (f : v506607 n → ℝ) (y v : v506607 n), DifferentiableAt ℝ f y →
    DifferentiableAt ℝ χ (f y) → w302613 (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * w302613 f y v
  bound : ∀ (n : ℕ) (f : v506607 n → ℝ) (y v a : v506607 n), ‖w302613 f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ ∧
    ‖v908891 v a‖ ^ 2 ≤ w142498 v * w142498 a ∧ ‖v‖ ^ 2 ≤ w142498 v ∧ w142498 v ≤ n * ‖v‖ ^ 2
  smooth : ∀ (n : ℕ) (g : v506607 n → ℂ) (y v : v506607 n), ContDiffAt ℝ ∞ g y →
    ContDiffAt ℝ ∞ (fun z => v809484 g z v) y ∧ ContDiffAt ℝ ∞ (fun z => w117638 g z v) y

structure w183268 : Prop where
  w074797 : ∀ (n : ℕ) (f g : v506607 n → ℝ) (c : ℝ) (y v : v506607 n), ContDiffAt ℝ 2 f y → ContDiffAt ℝ 2 g y →
    w292380 (fun z => f z + g z) y v = w292380 f y v + w292380 g y v ∧ w292380 (fun z => f z - g z) y v = w292380 f y v - w292380 g y v ∧
    w292380 (fun z => c * f z) y v = c * w292380 f y v ∧ w292380 (fun _ => c) y v = 0 ∧
    w292380 (fun z => f z * g z) y v = f y * w292380 g y v + w292380 f y v * g y + 2 * (w302613 f y v * conj (w302613 g y v)).re
  w048799 : ∀ (n : ℕ) (f g : v506607 n → ℝ) (y v : v506607 n),
    |w292380 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 ∧ (f =ᶠ[𝓝 y] g → w292380 f y v = w292380 g y v)
  symm : ∀ (n : ℕ) (g : v506607 n → ℂ) (y u v : v506607 n), ContDiffAt ℝ 2 g y →
    w117638 (fun z => w117638 g z u) y v = w117638 (fun z => w117638 g z v) y u
  parts : ∀ (n : ℕ) (O : Set (v506607 n)) (g θ : v506607 n → ℂ) (v : v506607 n), IsOpen O → ContDiffOn ℝ ∞ g O → w553128 O θ →
    w553128 O (fun z => g z * θ z) ∧ w553128 O (fun z => conj (θ z)) ∧ w553128 O (fun z => v809484 θ z v) ∧
    w553128 O (fun z => w117638 θ z v) ∧ ∫ y in O, g y * v809484 θ y v = -∫ y in O, v809484 g y v * θ y ∧
    ∫ y in O, g y * w117638 θ y v = -∫ y in O, w117638 g y v * θ y
  w759458 : ∀ (n k : ℕ) (t : Fin k → v506607 n → ℝ) (φ : v506607 n → ℝ) (y a : v506607 n) (b : ℂ),
    (∀ i, ContDiffAt ℝ 2 (t i) y) → w316019 (∑ i, t i) φ y a b = ∑ i, w316019 (t i) φ y a b
  w254452 : ∀ (n : ℕ) (τ τ' φ φ' : v506607 n → ℝ) (y a : v506607 n) (b : ℂ),
    (τ =ᶠ[𝓝 y] τ' → φ =ᶠ[𝓝 y] φ' → w316019 τ φ y a b = w316019 τ' φ' y a b) ∧ (y ∉ tsupport τ → w316019 τ φ y a b = 0)

def w854264 : Prop := ∀ (n : ℕ) (φ τ : v506607 n → ℝ) (α : v506607 n → v506607 n) (b : v506607 n → ℂ)
  (γ : Fin n → Fin n → v506607 n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ τ → (∀ y, 0 ≤ τ y) → MemLp α 2 → MemLp b 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0 ∧ ∀ j k, γ j k y = 0) →
  (∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0) → w957999 univ α γ → w376660 univ (fun y => Real.exp (-φ y) • α y) b →
    Integrable (fun y => w316019 τ φ y (α y) (b y)) ∧ ∫ y, w316019 τ φ y (α y) (b y) ≤ 0

def w672570 : Prop := ∀ (n : ℕ) (O : Set (v506607 n)) (φ τ : v506607 n → ℝ) (α : v506607 n → v506607 n) (b : v506607 n → ℂ),
  IsOpen O → ContDiffOn ℝ ∞ φ O → w670651 O τ → MemLp α 2 (volume.restrict O) → MemLp b 2 (volume.restrict O) →
  w957999 O α 0 → w376660 O (fun y => Real.exp (-φ y) • α y) b →
    IntegrableOn (fun y => w316019 τ φ y (α y) (b y)) O ∧ ∫ y in O, w316019 τ φ y (α y) (b y) ≤ 0

def v575130 : Prop := ∀ (n : ℕ) (B : Set (v506607 n)) (τ : v506607 n → ℝ), IsOpen B → w670651 B τ →
  ∃ (k : ℕ) (O : Fin k → Set (v506607 n)) (t : Fin k → v506607 n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ w670651 (O i) (t i)) ∧ τ = ∑ i, t i

def w579144 : Prop := ∀ (n : ℕ) (B Q : Set (v506607 n)), w737356 B → IsCompact Q → Q ⊆ B →
  ∃ (G : Set (v506607 n)) (κ : v506607 n → ℝ), IsOpen G ∧ Q ⊆ G ∧ IsCompact (closure G) ∧ closure G ⊆ B ∧
    ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ w292380 κ y v) ∧
    ∀ y ∈ B \ G, 1 ≤ κ y ∧ ∀ v, w142498 v ≤ w292380 κ y v

def w908695 : Prop := ∀ (n : ℕ) (B Q : Set (v506607 n)) (τ : v506607 n → ℝ), w737356 B → IsCompact Q → Q ⊆ B →
  ContDiffOn ℝ ∞ τ B → (∀ y ∈ B, 0 < τ y) → ∃ (G W : Set (v506607 n)) (τ' : v506607 n → ℝ), IsOpen G ∧ IsOpen W ∧ Q ⊆ G ∧
    G ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ B ∧ w670651 W τ' ∧ EqOn τ' τ G ∧ ∀ ε > (0 : ℝ), ∃ κ : v506607 n → ℝ,
      ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ w292380 κ y v) ∧
      ∀ y ∈ W \ G, Real.exp (-κ y) ≤ ε ∧ ∀ v, w292380 τ' y v ≤ τ' y * w292380 κ y v + ε * w142498 v

def w785510 : Prop := ∀ (n : ℕ) (s : v506607 n → ℝ) (y v : v506607 n) (L : ℝ), ContDiffAt ℝ 2 s y → s y ≤ 0 →
  Real.exp (s y) * (3 - s y - Real.exp (s y) + 4 * Real.exp (-s y)) ≤ 8 ∧ (0 ≤ L → 0 ≤ L + w292380 s y v →
    L + w292380 s y v ≤ (3 - s y - Real.exp (s y)) * L - w292380 (fun z => 3 - s z - Real.exp (s z)) y v -
      ‖w302613 (fun z => 3 - s z - Real.exp (s z)) y v‖ ^ 2 / (4 * Real.exp (-s y)))

def w560291 : Prop := ∀ (n : ℕ) (y : v506607 n) (δ : ℝ), 0 < δ →
  (∀ (ι : Type) [Fintype ι] (G : v506607 n → ι → ℂ), (∀ i, AnalyticAt ℂ (fun z => G z i) y) →
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + w142498 (G z))) y ∧ ∀ v, 0 ≤ w292380 (fun z => Real.log (δ + w142498 (G z))) y v) ∧
  ∀ l : v506607 n → ℂ, AnalyticAt ℂ l y → ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
    w292380 (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v = δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2

def v468098 : Prop := ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧
  ∀ z, ‖1 + z * h z‖ ≤ 1 ∧ ‖w117638 h z 1‖ ≤ c / ε ^ 2 ∧ (ε / 2 ≤ ‖z‖ → 1 + z * h z = 0)

def w821639 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ B : ℕ → Set (v506607 n), Monotone B ∧
  ⋃ k, B k = {ξ | MvPolynomial.eval ξ Δ ≠ 0} ∧
  ∀ k, w737356 (B k) ∧ IsCompact (closure (B k)) ∧ closure (B k) ⊆ {ξ | MvPolynomial.eval ξ Δ ≠ 0}

def w769482 : Prop := ∀ (n : ℕ) (a : v506607 (n + 1)),
  (∀ z, AnalyticAt ℂ (w282760 a) z ∧ ‖w282760 a z‖ ^ 2 ≤ (1 + w142498 a) * (1 + w142498 z) ∧ (w282760 a z = 0 ↔ v602423 a (Fin.tail z) = z) ∧
    w142498 z = ‖z 0‖ ^ 2 + w142498 (Fin.tail z : v506607 n)) ∧ Differentiable ℂ (v602423 a) ∧
  ∀ (G : v506607 n → ℝ≥0∞) (ε : ℝ),
    ∫⁻ z in {z | ‖w282760 a z‖ < ε}, G (Fin.tail z) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η

def v018682 : Prop := ∀ (w : ℂ) (q c t : ℝ) (m : ℕ), 0 ≤ q → 0 ≤ c → 0 < t →
  ⨆ k : ℕ, ENNReal.ofReal (‖w‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t))) =
    ‖w‖ₑ ^ 2 * (ENNReal.ofReal q ^ (-c) * ENNReal.ofReal (t ^ m)⁻¹)

def w618290 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (ψ : Y → ℝ) (c : ℝ)
  (T : Set (Y → v506607 n)) (a : Y → v506607 n), AEStronglyMeasurable ψ μ → (∀ᵐ x ∂μ, |ψ x| ≤ c) → (∀ t ∈ T, MemLp t 2 μ) →
  MemLp a 2 μ → ∃ α : Y → v506607 n, MemLp α 2 μ ∧ (∀ t ∈ T, ∫ x, v908891 (α x) (t x) ∂μ = 0) ∧
    ∫ x, w142498 (α x) * Real.exp (-ψ x) ∂μ ≤ ∫ x, w142498 (a x) * Real.exp (ψ x) ∂μ ∧
    ∀ v : Y → v506607 n, MemLp v 2 μ → (∀ t ∈ T, ∫ x, v908891 (v x) (t x) ∂μ = 0) →
      ∫ x, v908891 (v x) (a x) ∂μ = ∫ x, v908891 (v x) (Real.exp (-ψ x) • α x) ∂μ

def w996063 : Prop := ∀ (Y V : Type) [MeasurableSpace Y] [AddCommGroup V] [Module ℂ V] (μ : Measure Y)
  (D : V → Y → ℂ) (Λ : V →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M → (∀ a, MemLp (D a) 2 μ) → (∀ a a', D (a + a') =ᵐ[μ] D a + D a') →
  (∀ (c : ℂ) (a : V), D (c • a) =ᵐ[μ] c • D a) → (∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂μ) →
    ∃ h : Y → ℂ, MemLp h 2 μ ∧ ∫ x, ‖h x‖ ^ 2 ∂μ ≤ M ∧ ∀ a, Λ a = ∫ x, h x * D a x ∂μ

def v810778 : Prop := ∀ P : ℕ → (ℕ → ℕ) → Prop,
  (∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ)) →
  (∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ → P i ν') → ∃ ν, StrictMono ν ∧ ∀ i, P i ν

end w439130.w705092.v651840
