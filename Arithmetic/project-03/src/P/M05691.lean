import P.M96112
import P.M00167
import P.M09064

namespace w595962

open w242173.K w439130.w611278 MvPolynomial w277889

def w845944 (g M : ℕ) : Set (w935068 g M → ℂ) :=
  {p | ∃ τ, w137641 τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • w667951 M τ}

def w090824 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

noncomputable def w270997 {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K) (b : w935068 g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def w266929 : Prop := ∀ g M : ℕ, w493923 g ≤ M → 4 ∣ M → ∀ p : w935068 g M → ℂ, p ∈ w845944 g M ↔
  (∃ χ, w134742 χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (w742928 (w090824 g M)) →
    (∀ q ∈ w845944 g M, eval q G = 0) → eval p G = 0

def w876732 : Prop := ∀ g M : ℕ, w493923 g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (w935068 g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ w845944 g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ, d.degree ≤ w090824 g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (w270997 M (ex (2 / M ^ 2))) G) = 0)

def w947654 : Prop := ∀ g M : ℕ, w493923 g ≤ M → 4 ∣ M → ∀ (K : Type) [Field K] (i s : K →+* ℂ),
  (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ∃ (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ),
    (∀ c, ε c ^ M = 1) ∧ ∀ y : w935068 g M → K, i ∘ y ∈ w845944 g M →
      ∃ q ∈ w845944 g M, ∀ c, s (y c) = ε c * q (σ c)

def _root_.w277889.System.v774258 {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) → ξ ∈ K

end w595962
