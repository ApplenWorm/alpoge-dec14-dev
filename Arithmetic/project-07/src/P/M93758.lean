module
public import P.M35896
public import P.M05040
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section
namespace w439130.w979832.Pair
open w439130.w979832.w810551 MvPolynomial

def w218110 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    w248526 (w008284 y) ≤ w248526 e ∧ w248526 (w008284 (z - y)) ≤ w248526 e}

def w571267 (e Y : Fin 4 → ℤ) : ℤ := Finset.univ.gcd fun p : Fin 4 × Fin 4 => e p.1 * Y p.2 - e p.2 * Y p.1

def w124985 (ε : ℝ) : ℝ := (1 + 2 / ε) ^ (2 : ℝ) ^ (1 / ε)

def w878810 : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ w124985 ε * (N : ℝ) ^ ε

def v628191 : Prop := ∀ e Y : Fin 4 → ℤ, w013086 e = 1 → e ⬝ᵥ Y = 0 → Y ≠ 0 →
  0 < w571267 e Y ∧ ∃ (s : ℤ) (y₁ : Fin 4 → ℤ), Y = s • e + w571267 e Y • y₁ ∧ |s| ≤ w571267 e Y ∧
    ∀ j, |y₁ j| ≤ |Y j| + |e j|

def w815696 : Prop := ∀ e z y : Fin 4 → ℤ, w013086 e = 1 → y ∈ w218110 e z →
  0 < w571267 e (z - (2 : ℤ) • y) ∧ w571267 e (z - (2 : ℤ) • y) ∣ w248526 z

def w003672 : Prop := ∀ (e Y u v : Fin 4 → ℤ) (g : ℤ), e ⬝ᵥ Y = 0 → e ⬝ᵥ u = 0 → e ⬝ᵥ v = 0 → Y ⬝ᵥ u = 0 →
  Y ⬝ᵥ v = 0 → (∃ i j, u i * v j ≠ u j * v i) → (∀ i j, w571267 e Y * g ∣ 4 * (u i * v j - u j * v i)) →
    g ^ 2 * w248526 e * w248526 Y ≤ 16 * (w248526 u * w248526 v - (u ⬝ᵥ v) ^ 2)

def w165994 : Prop := ∀ (e e' w₁ w₂ v₁ v₂ : Fin 4 → ℤ) (g c α₁ α₂ β₁ β₂ : ℤ), w013086 e = 1 → g ≠ 0 →
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → (α₁ = 0 ∨ padicValInt q g ≤ padicValInt q α₁) ∧
    (α₂ = 0 ∨ padicValInt q g ≤ padicValInt q α₂)) →
  (2 : ℤ) • (α₁ • e' + g • w₁) = β₁ • e + c • v₁ → (2 : ℤ) • (α₂ • e' + g • w₂) = β₂ • e + c • v₂ →
    ∀ i j, c * g ∣ 4 * ((α₁ * e' i + g * w₁ i) * (α₂ * e' j + g * w₂ j) -
      (α₁ * e' j + g * w₁ j) * (α₂ * e' i + g * w₂ i))

def w675570 : Prop := ∀ (B : ℕ) (δ : ℝ), 0 < δ → 1 ≤ B → ∃ (N : ℕ) (cell : (Fin 4 → ℤ) → Fin N),
  (N : ℝ) ≤ (Real.logb 2 B + 2) * (8 * Real.exp (δ * Real.log B) + 2) ^ 4 ∧ ∀ y y' : Fin 4 → ℤ, y ≠ 0 → y' ≠ 0 →
    w248526 y ≤ B → w248526 y' ≤ B → cell y = cell y' →
      ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ w248526 y

def w734707 : Prop := ∀ D : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℝ, ∀ (e z : Fin 4 → ℤ) (j₁ j₂ m : Fin 4)
  (G : MvPolynomial (Fin 2) ℚ), z ≠ 0 → e m ≠ 0 → j₁ ≠ j₂ → m ≠ j₁ → m ≠ j₂ → G ≠ 0 → G.totalDegree ≤ D →
    ({y : Fin 4 → ℤ | e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧ eval ![(y j₁ : ℚ), y j₂] G = 0}.ncard : ℝ) ≤
      K * (w248526 z : ℝ) ^ ε

def w941552 : Prop := ∀ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ (e z : Fin 4 → ℤ) (c : ℤ) (S : Finset (Fin 4 → ℤ)),
  w013086 e = 1 → w248526 e ≤ B → w248526 z ≤ B → (∀ y ∈ S, y ∈ w218110 e z ∧ w571267 e (z - (2 : ℤ) • y) = c) →
    (∀ y ∈ S, ∀ y' ∈ S, ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ w248526 y) →
      (S.card : ℝ) ≤ Real.exp (δ * Real.log B)

def w866096 : Prop := v628191 → w815696
def w111118 : Prop := w905034 → w734707 → v628191 → w003672 → w165994 → w941552
def w814667 : Prop := w675570 → w878810 → w815696 → w941552 → ∃ C : ℝ → ℝ, w483981.w330378 C

theorem w546659 (frames : w905034) (w265778 : w734707) (divisors : w878810)
    (decomposition : v628191) (wedge : w003672) (w708810 : w165994) (cells : w675570)
    (content : w866096) (w817902 : w111118) (pair : w814667) : ∃ C : ℝ → ℝ, w483981.w330378 C :=
  pair cells divisors (content decomposition) (w817902 frames w265778 decomposition wedge w708810)

end w439130.w979832.Pair
