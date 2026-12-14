import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.E
open Matrix Complex NumberField Filter Topology

def w722121 : Prop := ∃ c : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (σ : L ≃ₐ[K] L) (r : ℕ), 0 < r → ∃ (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ r ∧ Q.IsMaximal ∧
    Ideal.absNorm (Q.under (𝓞 K)) = p ∧ IsArithFrobAt (𝓞 K) σ Q ∧
    (p : ℝ) ≤ (Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2) ^ c

instance : Fact (Nat.Prime 3) := Nat.fact_prime_three
def w275654 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)
  (H : Subgroup (GL (Fin n) k)) (𝔭 : Ideal (MvPolynomial (Fin n × Fin n) k)), 𝔭.IsPrime →
  (∀ A : Matrix (Fin n) (Fin n) k, (∃ g ∈ H, g.1 = A) ↔ ∀ f ∈ 𝔭, MvPolynomial.eval (fun i => A i.1 i.2) f = 0) →
  (∀ g ∈ H, ∃ g' ∈ H, g'.1 = g.1.map (· ^ p)) → ∀ a ∈ H, ∃ g ∈ H, g.1.map (· ^ p) = g.1 * a.1
def w654877 {σ R F : Type} [CommRing R] [CommRing F] (j : MvPolynomial σ R →+* F) (k : ℕ) (x : F) : Prop :=
  ∃ (m : ℕ) (a : Fin m → MvPolynomial σ R), (∀ i, (a i).IsHomogeneous (k * (m - i))) ∧ x ^ m + ∑ i, j (a i) * x ^ (i : ℕ) = 0
def v019152 : Prop := ∀ (e k δ : ℕ) (F : Type) [Field F] [Algebra ℂ F] (j : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] F)
  (E : Subfield F) (V : Submodule ℂ F), Function.Injective j → (∀ x ∈ V, w654877 j.toRingHom k x ∧ x / j (.X 0) ^ k ∈ E) →
  (∀ x : Fin (δ + 1) → F, (∀ i, x i ∈ E) → ∃ a : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ, a ≠ 0 ∧ ∑ i, j (a i) * x i = 0) →
  (∀ i, j (.X i) / j (.X 0) ∈ E) → (∀ z : ℂ, algebraMap ℂ F z ∈ E) → Module.rank ℂ V ≤ (δ * (k + 1) ^ e : ℕ)
def w963937 : Prop := ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (m n q : ℕ) (A : Matrix (Fin m) (Fin n) K) (H : ℝ),
  (∀ i, Height.logHeight (A i) ≤ H * Module.finrank ℚ K) → 0 ≤ H → 0 < q → n ≤ (q + 1) * m + Module.finrank K
    (Submodule.span K {x | A *ᵥ x = 0 ∧ ∀ j, IsIntegral ℤ (x j) ∧ house (x j) ≤ (Module.finrank ℚ K + n + 2) ^ c *
      Real.exp (c * Real.log |(discr K : ℝ)| / Module.finrank ℚ K + H / q)})
def w954633 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[3])
  (ξ : Matrix (Fin n) (Fin n) ℤ_[3] →ₗ[ℤ_[3]] ℤ_[3]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
    (∀ g ∈ G₂, (∀ i j, (3 : ℤ_[3]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0
def w370804 : Prop := ∀ c : ℕ, ∃ e : ℕ, ∀ (P : ℕ → Prop) (X : ℝ), 2 ≤ X → (∃ y, P y) →
  (∀ y, P y → ∃ y', P y' ∧ (y' : ℝ) ≤ (X + Real.log y) ^ c) → ∃ y, P y ∧ (y : ℝ) ≤ X ^ e

end w581521.E
