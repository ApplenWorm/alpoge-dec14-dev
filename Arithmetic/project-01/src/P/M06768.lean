import Mathlib

set_option autoImplicit false
noncomputable section
namespace w265859.w056596
open Filter Topology Metric MvPolynomial

abbrev E (n : ℕ) := Fin n → ℂ
variable {n : ℕ}
def w269636 (w : Fin n → ℝ) (t : ℝ) (z : E n) : E n := fun i => Real.exp (t * w i) * z i
def w654877 (w : Fin n → ℝ) (a : ℝ) (h : E n → E n) : Prop :=
  ∀ i, ∃ P : MvPolynomial (Fin n) ℂ, P.IsWeightedHomogeneous w (w i + a) ∧ ∀ z, h z i = eval z P
structure v528738 (w : Fin n → ℝ) (A : E n ≃ E n) : Prop where
  pos : ∀ i, 0 < w i
  wt : w654877 w 0 A ∧ w654877 w 0 A.symm
  sub : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (k : ℤ) z, ‖z‖ ≤ 1 → ‖w269636 w (-k) ((A ^ k : Equiv.Perm _) z)‖ ≤ C * Real.exp (ε * |(k : ℝ)|)
def w635497 : Prop := ∀ n m (U : Set (E n)) (f : ℕ → E n → E m) (C : ℝ), IsOpen U → (∀ k, DifferentiableOn ℂ (f k) U ∧
  ∀ z ∈ U, ‖f k z‖ ≤ C) → ∃ (φ : ℕ → ℕ) (g : E n → E m), StrictMono φ ∧ AnalyticOnNhd ℂ g U ∧
    TendstoLocallyUniformlyOn (f ∘ φ) g atTop U ∧ TendstoLocallyUniformlyOn (fun k => fderiv ℂ (f (φ k))) (fderiv ℂ g) atTop U
def v896959 : Prop := ∀ n (Φ : E n → E n) (L : E n ≃L[ℂ] E n), AnalyticAt ℂ Φ 0 → Φ 0 = 0 → fderiv ℂ Φ 0 = L → ‖(L : E n →L[ℂ] E n)‖ < 1 →
  ∃ (w : _) (A : E n ≃ E n) (H : E n → E n) (M : E n ≃L[ℂ] E n), v528738 w A ∧ AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ fderiv ℂ H 0 = M ∧
    ∀ᶠ z in 𝓝 0, A (H (Φ z)) = H z
def w746031 {X : Type} (U : Set (E n)) (G : E n → X) (ξ : E n → E n) : Prop := DifferentiableOn ℂ ξ U ∧
  ∀ (γ : ℝ → E n) (a b : ℝ), (∀ t ∈ Set.Icc a b, γ t ∈ U ∧ HasDerivAt γ (ξ (γ t)) t) → a ≤ b → G (γ a) = G (γ b)
def w376750 : Prop := ∀ n (X : Type) [MetricSpace X] (U : Set (E n)) (G : E n → X), IsOpen U → ContinuousOn G U →
  (∀ ξ, DifferentiableOn ℂ ξ U → ∀ z ∈ U, ∃ φ : ℂ × E n → E n, AnalyticAt ℂ φ (0, z) ∧
    ∀ᶠ p : ℂ × E n in 𝓝 (0, z), φ (0, p.2) = p.2 ∧ HasDerivAt (fun t => φ (t, p.2)) (ξ (φ p)) p.1) ∧
  (∀ (k : ℕ → E n → E n) (a : ℕ → ℝ) ξ, DifferentiableOn ℂ ξ U → (∀ i, 0 < a i) → Tendsto a atTop (𝓝 0) →
    (∀ i, ∀ z ∈ U, k i z ∈ U → G (k i z) = G z) → TendstoLocallyUniformlyOn (fun i z => (a i)⁻¹ • (k i z - z)) ξ atTop U →
      w746031 U G ξ) ∧
  (∀ ξ η (c : ℝ), w746031 U G ξ → w746031 U G η → w746031 U G (ξ + c • η) ∧ w746031 U G (VectorField.lieBracket ℂ ξ η)) ∧
  ∀ (ξ : ℕ → E n → E n) η, (∀ i, w746031 U G (ξ i)) → TendstoLocallyUniformlyOn ξ η atTop U → w746031 U G η
def w367357 : Prop := ∀ n (w : Fin n → ℝ) A (𝒢 : ℝ → Submodule ℝ (E n → E n)), v528738 w A →
  (∀ r > 0, (∀ ξ ∈ 𝒢 r, DifferentiableOn ℂ ξ (ball 0 r) ∧ ∀ r' (k : ℤ), Set.MapsTo (A ^ k : Equiv.Perm _) (ball 0 r') (ball 0 r) →
    (fun z => fderiv ℂ (A ^ (-k) : Equiv.Perm _) ((A ^ k : Equiv.Perm _) z) (ξ ((A ^ k : Equiv.Perm _) z))) ∈ 𝒢 r') ∧
    ∀ (ξ : ℕ → E n → E n) η, (∀ i, ξ i ∈ 𝒢 r) → TendstoUniformlyOn ξ η atTop (ball 0 r) → η ∈ 𝒢 r) →
  ∀ r > 0, ∀ ξ ∈ 𝒢 r, ∀ N : ℕ, ∃ (s : Finset ℝ) (η : ℝ → E n → E n), (∀ a, w654877 w a (η a) ∧ ∀ r' > 0, η a ∈ 𝒢 r') ∧
    (ξ - ∑ a ∈ s, η a) =O[𝓝 0] fun z => ‖z‖ ^ N
def w564082 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] (g : ℝ → Submodule ℝ L) (B : ℝ → LinearMap.BilinForm ℝ L) (w : ℝ),
  0 < w → (∀ a b, ∀ x ∈ g a, ∀ y ∈ g b, ⁅x, y⁆ ∈ g (a + b)) → (∃ a₀, ∀ a < a₀, g a = ⊥) → (∀ a, 0 < a → a < w → g a = ⊥) →
  (∀ a < 0, FiniteDimensional ℝ (g a) ∧ (B a).IsSymm ∧ ∀ x ∈ g a, (x ≠ 0 → 0 < B a x x) ∧ ∀ k ∈ g 0, B a ⁅k, x⁆ x = 0) →
  ∀ ζ ∈ g w, ∀ x ∈ g (-w), ∀ a < 0, ∀ y ∈ g a, ⁅⁅ζ, x⁆, y⁆ = 0
def v201174 (w : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := .of fun i j => if w i = w j then g i j else 0
def w031952 : Prop := ∀ n (w : Fin n → ℝ) (G : Subgroup (GL (Fin n) ℂ)) (A : GL (Fin n) ℂ), v201174 w A.1 = A.1 → (∀ g, g ∈ G ↔ A * g * A⁻¹ ∈ G) →
  (∀ g ∈ G, (∀ i j, g.1 i j ≠ 0 → w i ≤ w j) ∧ v201174 w g.1 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
    Tendsto (fun k : ℕ => (A⁻¹ ^ k * g * A ^ k).1 - v201174 w (A⁻¹ ^ k * g * A ^ k).1) atTop (𝓝 0) ∧
    ∀ g' ∈ G, ∀ᶠ x in 𝓝 (1 : GL (Fin n) ℂ), x ∈ Subgroup.closure {g, g'} → x = 1) →
  ∃ (S : Set (GL (Fin n) ℂ)) (T : Finset (GL (Fin n) ℂ)) (V : Submodule ℂ (E n)), S ⊆ G ∧ (∀ g ∈ G, ∃ t ∈ T, t⁻¹ * g ∈ S) ∧
    (∀ g ∈ insert A S, ∀ v ∈ V, g.1.mulVec v ∈ V) ∧ (∀ v ∈ V, (∀ g ∈ G, g.1.mulVec v = v) → v = 0) ∧
    ∀ g ∈ S, ∀ v, ((g.1 - 1) ^ n).mulVec v ∈ V

end w265859.w056596
