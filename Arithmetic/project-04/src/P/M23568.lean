import P.M58685

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092
open w772194 (v506607 w142498)

def v938478 : Prop := ∀ n : ℕ, ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1))
  (a : v506607 (n + 1)) (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ), U.w169128 → (U.slice a).Δ ≠ 0 →
  (∀ i, U.w750543 (g i)) → 0 ≤ c → 1 ≤ m → ∀ f ∈ (U.slice a).v124024 ((U.slice a).v434556 g c m),
    ∃ F ∈ U.v124024 (U.v434556 g c (m + 1)), EqOn F f (U.slice a).Ω ∧
      U.v296260 (fun x => ‖F x‖ₑ ^ 2 * U.v434556 g c (m + 1) x) ≤
        C * ENNReal.ofReal (1 + w142498 a) * (U.slice a).v296260 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).v434556 g c m x

def w558446 : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ (X : Type) [TopologicalSpace X] (U : w166840 X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.w169128 → (∀ i, U.w750543 (g i)) → 0 ≤ c → ∀ x₀ ∈ U.Ω, 0 < v728589 g x₀ →
    ∃ F ∈ U.v124024 (U.v434556 g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.v288850 (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.v296260 (fun x => ‖F x‖ₑ ^ 2 * U.v434556 g c (n + 1) x) ≤
        ENNReal.ofReal (C * (1 + w142498 (U.p x₀)) ^ n * v728589 g x₀ ^ (-c))

def w184553 {d : ℕ} (E : ℕ → w179078 (d + 2)) : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
  (U : w166840 X (n + 1)) (y : X → v506607 (d + 2)) (L : X → ℝ) (c : ℝ), U.w712291 → U.w919787 y → U.v414791 L → 0 < c →
  (∃ᶠ j in atTop, c * (E j).deg ≤ dim ((U.pull ((E j).proj y)).v832321 (L ∘ (E j).proj y))) →
    ∃ᶠ l in v094498 n, (U.v532100 l).v838020 (v034202 y) ≤ 2 * (U.v532100 l).v838020 L

def w828372 : Prop := ∀ d : ℕ, ∃ E : ℕ → w179078 (d + 2), w184553 E

variable {X : Type} [TopologicalSpace X] {n d : ℕ}

def w166840.v248192 (U : w166840 X n) (y : X → v506607 d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • v034202 y + (v.2.2 : ℝ) • κ

structure w166840.w487496 (U : w166840 X n) (y : X → v506607 d) (κ : X → ℝ) : Prop where
  free : ∃ c : ℕ, U.w026923 (κ + (c : ℝ) • U.α)
  finite : ∀ ε > (0 : ℝ), U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * v384309 y x))) < ⊤
  bounded : ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.v372544 π e → w738314 y π →
    (U.pull π).v179057 (U.v248192 y κ v ∘ π) ⊆ (U.pull π).v832321 ((κ + U.v248192 y κ v) ∘ π)
  exact : ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k → (∀ i, σ i ∈ U.v832321 ((k : ℝ) • U.v248192 y κ v)) →
    ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.w750543 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.v248192 y κ v x + c * U.α x)) ∧
      v728589 σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

def v204334 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (y : X → v506607 (d + 2))
  (κ : X → ℝ) (b : Fin (n + 1) → Fin (d + 2)), U.w712291 → IsOpen U.Ω → U.w919787 y →
    U.Indep (fun i x => y x (b i)) 1 → U.w487496 y κ → ∀ ε > (0 : ℝ), U.w618655 (κ - v034202 y + ε • U.α)

structure w997902 : Prop where
  w292380 : w772194.w566298
  green : w772194.w010338
  w357069 : w772194.w316825
  w951385 : w772194.w743135
  w314126 : w772194.w225407
  basic : w772194.w764855
  weak : w772194.w095509
  w345583 : w772194.w823998

structure v602443 : Prop where
  w519636 : w997902
  w793227 : w742713
  mass : w145061
  cover : w875126
  slice : w962545
  line : w726479
  w338512 : w879523
  w998366 : w110100
  bernstein : v693902
  pointwise : v688080
  w329465 : w722552
  change : w857110
  w456633 : w923303
  w265628 : w845019
  w076362 : w934778
  w446309 : w216090
  degree : w359346
  w515110 : w234647

end w439130.w705092
