module
public import P.M97282

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

def w027890 (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def w449064 (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * w027890 n (1 / κ) ≤ 1

def w696871 (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def w000119 (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def w123670 (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → w206100 F x y ≠ 0 → C * (1 + Real.log (w859874 F)) ≤ Real.log (w696871 x y) →
    ((d : ℝ) - κ - β) * Real.log (w696871 x y) < Real.log |(w206100 F x y : ℝ)|

def w108769 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, w449064 n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w123670 d κ β C F

def w179026 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w449064 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w123670 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w093181 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ w179026 fun n d t => C (n, d, t)

def w433496 (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def w322954 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w433496 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w123670 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w901609 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (v804937 f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def w483595 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, w901609 d ε C

def w006371 (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → w901609 d (1 / ((t : ℝ) + 1)) (C d t)

def w043546 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ w006371 fun d t => C (d, t)

theorem w930893 : w449064 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [w027890, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem w787997 : w433496 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem w449142 :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ w206100 (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [w206100]

end w439130.v447140
