module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def w736966 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 2 => Fintype.piFinset fun _ : Fin 2 =>
    Finset.Icc (-(T : ℤ)) T).filter
    fun M => (Matrix.of M).det = 1 ∧ (Matrix.of M).map (Int.cast : ℤ → ZMod p) = g).card

def w418246 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ZMod p)) (T : ℕ), p ^ 12 ≤ T → 2 ^ 800 ≤ T →
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      w736966 p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T

noncomputable def w556623 (k : ℝ) (F : ℍ → ℂ) (ζ : ℍ) : ℝ := ‖F ζ‖ * ζ.im ^ k

noncomputable def w409926 : ℍ := ⟨3 / 2 * Complex.I, by simp⟩

noncomputable def w494153 (k T : ℝ) (M n : ℕ) : ℝ :=
  100 * Real.exp 4 * k * T ^ 2 * (2 * Real.log T + 5) / (M * n)

def w158472 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (red : SL(2, ℤ) →* G) (F : G → ℍ → ℂ) (k T : ℝ) (M : ℕ),
    (∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F g)) → (∀ g, IsBoundedAtImInfty (F g)) → 0 ≤ k → 1 ≤ T →
    0 < M →
    (∀ g (γ : SL(2, ℤ)) z, w556623 k (F g) (γ • z) = w556623 k (F (g * red γ)) z) →
    (∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧ ∀ γ ∈ t, red γ = h ∧ ∀ i j, |(γ i j : ℝ)| ≤ T) →
    ∃ w ∈ Metric.ball w409926 (1 / 5), ∀ g (ζ : ℍ),
      w556623 k (F g) ζ ^ Fintype.card G ≤ (∏ g', w556623 k (F g') w) *
        Real.exp (Fintype.card G * (k * |Real.log ζ.im| + w494153 k T M (Fintype.card G)))

end w387988
