import P.M06768

set_option autoImplicit false
noncomputable section
namespace w447820.w488775
open Filter Topology Metric MvPolynomial MeasureTheory
open Function (Injective Surjective Bijective)
open w265859.w056596 (E v528738 v896959)

abbrev w964983 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : E n → V) (a : E n) (r : ℝ) : Prop := AnalyticOnNhd ℂ f (ball a r)
def w590551 : Prop := ∀ n (a : E n) (r S α T : ℝ) (Q : E n → ℂ), 0 < S → 0 < α → 0 < T → DifferentiableOn ℂ Q (ball a (4 * r)) →
  (∀ z ∈ ball a (4 * r), ‖Q z‖ ≤ S) → ∀ p ∈ ball a r, S * Real.exp (-α) ≤ ‖Q p‖ →
    volume.real {z ∈ ball a r | ‖Q z‖ ≤ S * Real.exp (-(T * α))} * T ≤ 4 ^ n * volume.real (ball a r)
def w456900 : Prop := ∀ n (N : ℕ) (a b : E n) (r ρ : ℝ), 0 < ρ → ball b ρ ⊆ ball a r → ∃ T > (0 : ℝ), ∀ (Q : Fin N → E n → ℂ) (S α : ℝ), 0 < S → 0 < α →
  (∀ j, DifferentiableOn ℂ (Q j) (ball a (4 * r)) ∧ (∀ z ∈ ball a (4 * r), ‖Q j z‖ ≤ S) ∧ ∃ p ∈ ball a r, S * Real.exp (-α) ≤ ‖Q j p‖) →
    ∃ z ∈ ball b ρ, ∀ j, S * Real.exp (-(T * α)) < ‖Q j z‖
def w288750 : Prop := ∀ n, ∃ A ≥ (1 : ℝ), ∀ (c : E n) (δ : ℝ) (g : E n → ℂ), 0 < δ → w964983 g c (2 * δ) →
  2 * volume.real {v ∈ ball (0 : E n) 1 | ∃ τ : ℂ, ‖τ‖ ≤ δ ∧ g (c + τ • v) = 0} ≤ volume.real (ball (0 : E n) 1) → ∀ z ∈ ball c (δ / A), g z ≠ 0
def w997872 {n : ℕ} (q w : MvPolynomial (Fin n) ℂ) (D : ℝ) : Prop := w ≠ 0 ∧ 0 ≤ D ∧ ∃ K : ℝ, ∀ z, eval z w ≠ 0 → ‖eval z q‖ ≤ K * (1 + ‖z‖) ^ D
def w195618 : Prop := ∀ n, (∀ w : MvPolynomial (Fin n) ℂ, w ≠ 0 → Dense {z | eval z w ≠ 0}) ∧ ∀ (q w : MvPolynomial (Fin n) ℂ) D, w997872 q w D →
  (∀ c v : E n, ∃ p : Polynomial ℂ, (p.natDegree : ℝ) ≤ D ∧ ∀ τ : ℂ, p.eval τ = eval (c + τ • v) q) ∧
  ∀ (a : E n) (ρ S : ℝ), 0 < ρ → (∀ z ∈ ball a ρ, eval z w ≠ 0 → ‖eval z q‖ ≤ S) → ∀ z, ‖eval z q‖ ≤ S * (2 + 2 * ‖z - a‖ / ρ) ^ D
def w008321 : Prop := ∀ n, ∃ C : ℝ, ∀ (a : E n) (r δ D K : ℝ) (J : Type) [Fintype J] (g : J → E n → ℂ) (q w : MvPolynomial (Fin n) ℂ),
  0 < δ → δ ≤ r → q ≠ 0 → w997872 q w D → (∀ j, w964983 (g j) a r ∧ (∀ z ∈ ball a r, ‖g j z‖ ≤ K) ∧ ∃ z ∈ ball a (r - δ), g j z = 0) →
  (∀ z ∈ ball a r, eval z w ≠ 0 → ‖eval z q‖ ≤ K * ∏ j, ‖g j z‖) → (Fintype.card J : ℝ) ≤ C * D * (r / δ) ^ (2 * n)
def w710439 : Prop := ∀ C ε : ℝ, 0 < ε → ∃ Γ : Finset ℂ, 0 ∉ Γ ∧ ∀ n (a : E n) r (φ : E n → ℂ), w964983 φ a r →
  (∀ z ∈ ball a r, ‖φ z‖ ≤ C ∧ φ z ∉ Γ) → ∀ z ∈ ball a (r / 8), ‖φ z - φ a‖ ≤ ε
def w057177 : Prop := ∀ n (N : ℕ) (a : E n) r (χ : E n → Polynomial ℂ), (∀ k, w964983 (fun z => (χ z).coeff k) a r) →
  (∀ z ∈ ball a r, (χ z).Monic ∧ (χ z).natDegree = N ∧ (χ z).Separable) → ∃ θ : Fin N → E n → ℂ, (∀ j, w964983 (θ j) a r) ∧
    ∀ z ∈ ball a r, Injective (θ · z) ∧ Set.range (θ · z) = {τ | (χ z).IsRoot τ}
def w240745 : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Module.Finite A B], Injective (algebraMap A B) → ∃ (w : A) (χ : Polynomial A) (θ : B),
    w ≠ 0 ∧ χ.Monic ∧ 0 < χ.natDegree ∧ (∀ P : B, ∃ p : Polynomial A, w • P = Polynomial.aeval θ p) ∧
    (∀ a : A →ₐ[ℂ] ℂ, a w ≠ 0 → (χ.map a.toRingHom).Separable ∧ Set.BijOn (fun b : B →ₐ[ℂ] ℂ => b θ)
      {b | ∀ x, b (algebraMap A B x) = a x} {τ | (χ.map a.toRingHom).IsRoot τ}) ∧
    ∀ P : B, ∃ Q : A, (P ≠ 0 → Q ≠ 0) ∧ P ∣ algebraMap A B Q ∧ ∀ a : A →ₐ[ℂ] ℂ, a w ≠ 0 →
      a Q = ∏ᶠ b ∈ {b : B →ₐ[ℂ] ℂ | ∀ x, b (algebraMap A B x) = a x}, b P
def w453838 : Prop := ∀ n (P : Set (E n)), ∀ p ∈ P, (∀ x ∈ P, ∃ g, AnalyticAt ℂ g p ∧ g p = x ∧ Surjective (fderiv ℂ g p) ∧ Set.MapsTo g P P) →
  (∀ q : E n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, x ∈ P → q x = 0) → fderiv ℂ q p = 0) →
  ∀ q : E n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, x ∈ P → q x = 0) → q =ᶠ[𝓝 p] 0
def w149537 : Prop := ∀ n (p : E n) (q : E n → ℂ) (ρ : ℝ), 0 < ρ → AnalyticAt ℂ q p → fderiv ℂ q p ≠ 0 → ∃ V ∈ 𝓝 p, ∀ T : ℝ,
  ∃ (H : MvPolynomial (Fin n) ℂ) (z₀ : E n), z₀ ∈ ball p ρ ∧ eval z₀ H ≠ 0 ∧
    ∀ x ∈ V, q x = 0 → ‖eval x H‖ ≤ ‖eval z₀ H‖ * Real.exp (-(T * (H.totalDegree + 1)))
def w600981 : Prop := ∀ n (ι : Type) [Fintype ι] (f : (ι → ℂ) → ι → ℂ) (C : Set (ι → ℂ)) (s : E n → ι → ℂ) (g : E n → E n) (p : E n),
  AnalyticOnNhd ℂ f Set.univ → Set.MapsTo f C C → AnalyticAt ℂ s p → AnalyticAt ℂ g p → g p = p → Bijective (fderiv ℂ g p) → ‖fderiv ℂ g p‖ < 1 →
  (∀ᶠ z in 𝓝 p, s z ∈ C ∧ f (s (g z)) = s z) → ∃ (w : _) (A : E n ≃ E n) (ψ : E n → ι → ℂ) (H : E n → E n), v528738 w A ∧
    AnalyticOnNhd ℂ A Set.univ ∧ AnalyticOnNhd ℂ ψ Set.univ ∧ (∀ z, ψ z ∈ C ∧ f (ψ z) = ψ (A z)) ∧ AnalyticAt ℂ H p ∧ H p = 0 ∧
    map H (𝓝 p) = 𝓝 0 ∧ ∀ᶠ z in 𝓝 p, ψ (H z) = s z

end w447820.w488775
