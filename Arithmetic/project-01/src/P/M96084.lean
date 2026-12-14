import P.M21679
import P.M17741

set_option autoImplicit false

noncomputable section
namespace w810138.N
open Matrix Complex

def w794850 {g : ℕ} (τ : w300491 g) : Prop := τ ∈ w499241 g ∧ (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

def v040221 (g : ℕ) : ℕ := 2 * ((g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1))

def w679189 : Prop := ∀ g, (∀ τ ∈ w499241 g, ∃ γ : w467740 g, w794850 (v089970 γ.1 τ)) ∧ ∀ τ : w300491 g, w794850 τ → v354052 (1 / v040221 g) τ

def w111859 (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2
def w530582 (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2
def w969275 (g : ℕ) : ℕ := 2 * w530582 g (v040221 g) * (2 * w111859 g (v040221 g))
def w413882 (g : ℕ) : ℕ := 2 * (4 * g + 3) * v040221 g ^ 2 + 1
def w208090 (g : ℕ) : ℕ := ((2 * w413882 g) ^ (2 * g) + 1) * ((g + 1) * ((g + 1) * (2 * w413882 g) ^ 2) ^ g) + 16
def w756520 (g : ℕ) : ℕ := 2 * w413882 g * (w208090 g).factorial
def w023402 (g n : ℕ) : ℕ := w969275 g * w756520 g * w111859 g n
def v989340 (g n : ℕ) : ℕ := (6 * n ^ 2) ^ (g * 4 ^ g) + 32 * n

def w778139 (g M n : ℕ) : Prop := ∀ τ : w300491 g, v354052 (1 / n) τ → (∃ i, 1 / (v989340 g n : ℝ) ≤ ‖w814753 M τ i‖) ∧
  (∀ i, ‖w814753 M τ i‖ ≤ v989340 g n) ∧
  ∀ T ∈ w102747 g M, ‖∏ i ∈ T, w814753 M τ i‖ ≤ v989340 g n * Real.exp (-(1 / (v989340 g n : ℝ) * ∑ i, (τ i i).im))

def w686423 : Prop := ∀ g n M, 0 < n → 0 < M → w023402 g n ∣ M → 4 ∣ M ∧ Base g M (1 / n) (w102747 g M) ∧ w778139 g M n

def w938703 : Prop := ∀ g L, 0 < L → w969275 g ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ w499241 g, ∃ τ' ∈ w499241 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : w613553 g → ℤ, σ (w456816 τ fun i => (y i : ℚ) / L) =
      κ * w456816 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : v460876 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

def w736369 (w499190 : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop := ∀ g, 0 < w499190 g ∧ ∀ M, 0 < M → w499190 g ∣ M →
  ∀ (τ : w300491 g) (k : w645496.w870640) [NumberField k] (c₀ : w529675 g M) (y : w529675 g M → k),
    w645496.w231743 M k τ → w814753 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = v455516 M c₀ τ c) →
    Height.logHeight y ≤ A g M * (Module.finrank ℚ k : ℝ) ^ B g * (1 + Real.log |(NumberField.discr k : ℝ)|)

def w159638 (w499190 : ℕ → ℕ) (rel : ℕ → ℕ → ℕ) : Prop := ∀ g, 0 < w499190 g ∧ ∀ M, 0 < M → w499190 g ∣ M →
  (∀ f : Option (Option (w468798.w612121 g)) → w529675 g M, ∃ R : MvPolynomial (Option (Option (w468798.w612121 g))) ℤ, R ≠ 0 ∧
    w250134.w418758 R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ w499241 g, MvPolynomial.aeval (fun o => s * w814753 M τ (f o)) R = 0) ∧
  ∀ (E : Fin g → w529675 g M) (f : Option (w468798.w612121 g) → w529675 g M), ∃ R : MvPolynomial (Option (Option (w468798.w612121 g))) ℤ, R ≠ 0 ∧
    w250134.w418758 R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ w499241 g, MvPolynomial.aeval (fun o : Option (Option (w468798.w612121 g)) =>
      o.elim (s ^ (g + 2) * (Matrix.of fun i j => w468798.w901389 τ (fun a => ((E i a : ℕ) : ℂ) / M) j).det)
        fun i => s * w814753 M τ (f i)) R = 0

theorem w546157 (g : ℕ) : 0 < v040221 g := by unfold v040221; positivity

theorem w931955 (g : ℕ) : 0 < w969275 g := by unfold w969275 w530582 w111859; positivity

theorem w856901 (g n : ℕ) : 0 < w023402 g n := by
  have := w931955 g
  unfold w023402 w756520 w413882 w111859; positivity

end w810138.N
