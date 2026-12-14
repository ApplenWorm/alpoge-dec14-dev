module
public import P.M16399

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

def w475690 : Prop :=
  ∀ g : ℕ, ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ F : (Fin g → ℂ) → ℂ, w182735 (a + b) τ F → F ∈ w837763 a b τ

def w315798 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (w405514 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧ eval x (w787330 T) ≠ 0) →
        x ∈ w479845 g M

def w446931 : Prop :=
  ∀ g M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∃ T : Finset (w935068 g M), w699993 M T ∧ eval (w453003 M τ) (w787330 T) ≠ 0

def w277443 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ f : Frame g M, w593078 M τ f ≠ 0

def w826121 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      IsUnit (w072645 γ τ).det ∧ w137641 (w078386 γ τ) ∧
        ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
          w078386 (γ' * γ) τ = w078386 γ' (w078386 γ τ)

def w614485 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def w293708 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
      ((w078386 γ' τ).map Complex.im).det ≤ ((w078386 γ τ).map Complex.im).det

def w676422 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, w700251 c (w078386 γ τ)

def w453798 : Prop :=
  w826121 → w614485 → w293708 → w676422

def w741458 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → w137641 τ →
    ∀ u : Fin g → ℤ, w182735 a τ (w330729 a τ u)

def w757716 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → w137641 τ →
    ∀ f : (Fin g → ℂ) → ℂ, w182735 a τ f → f ∈ Submodule.span ℂ (Set.range (w330729 a τ))

def w929700 : Prop :=
  ∀ (g a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → 0 < b → w137641 τ →
    ∀ (u v : Fin g → ℤ) (z : Fin g → ℂ),
      w330729 a τ u z * w330729 b τ v z =
        ∑' d : Fin g → ℤ, w307526 a b τ u v d * w330729 (a + b) τ (u + v + (a : ℤ) • d) z

def w459314 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    w700251 c τ → ∀ κ : ℝ, K ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def w955950 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      ∀ F : (Fin g → ℂ) → ℂ, w182735 (a + b) τ F → F ∈ w837763 a b τ

def w466986 : Prop :=
  w741458 → w757716 → w929700 → w459314 → w955950

def w696175 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ), IsUnit A.det ∧
        ∀ a : ℕ, 0 < a → ∀ f : (Fin g → ℂ) → ℂ,
          w182735 a (w078386 γ τ) f ↔
            w182735 a τ (fun z => exp (a * q z) * f (A *ᵥ z + ε))

def w255797 : Prop :=
  w826121 → w676422 → w955950 → w696175 →
    w475690

end w439130.w611278
