module
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def w206100 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def w859874 (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def w136728 (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def w417255 (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure v999155 (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  w073250 : Nat.Coprime a b
  w641148 : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  w495215 : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  w844389 : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def v475981 (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, w206100 Φ x y ≠ 0 → C0 + C1 * Real.log (w859874 Φ) ≤ Real.log (w136728 a b x y) →
    w136728 a b x y ^ ((δ : ℝ) - w417255 a b δ - β) < |(w206100 Φ x y : ℝ)|

def w015975 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - w417255 a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, v999155 a b δ Φ → v475981 a b δ β C0 C1 Φ

def w528308 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - w417255 a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, v999155 a b δ Φ → ∃ C0 : ℝ, v475981 a b δ β C0 0 Φ

def w123765 : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - w417255 a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, v999155 a b δ Φ →
        v475981 a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def w881086 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - w417255 a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, v999155 a b δ Φ →
    v475981 a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def w857120 (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, w206100 F x y ≠ 0 → C0 + C1 * Real.log (w859874 F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(w206100 F x y : ℝ)|

def w376043 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, w857120 d β C0 C1

def v804937 (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def w913962 (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (v804937 f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def w456534 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, w913962 d β C0 C1

def w090082 : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      w857120 d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      w913962 d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def w593926 (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    w857120 d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ w913962 d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def w379987 (β w214124 : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → w214124 ≤ w136728 2 3 x y → w136728 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → w214124 ≤ w136728 2 3 x y →
      w136728 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def w901072 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ w214124 : ℝ, w379987 β w214124

def w407923 (w214124 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → w379987 (1 / ((n : ℝ) + 1)) (w214124 n)

def w931733 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def w431151 (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def w478572 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def w792351 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem w764709 (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * w478572 c x y ^ 3 - w792351 c x y ^ 2 = 27 * w431151 c * w931733 c x y ^ 2 := by
  unfold w478572 w792351 w431151 w931733; ring

def w316110 (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def w974600 (β w214124 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), w431151 c ≠ 0 → w931733 c x y ≠ 0 → w214124 ≤ w136728 2 3 (w478572 c x y) (w792351 c x y) →
    w136728 2 3 (w478572 c x y) (w792351 c x y) ^ (6 - 2 * w316110 β) < 27 * |(w431151 c : ℝ)| * (w931733 c x y : ℝ) ^ 2

def w575222 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ w214124 : ℝ, w974600 β w214124

def w000344 (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def w805907 (β w214124 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → w931733 c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * w000344 c * max 1 w214124 ≤ y →
      (2 * w000344 c * y) ^ (-w316110 β) / 150 < |α - x / y|

def w527328 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ w214124 : ℝ, w805907 β w214124

def w006829 (w214124 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    w974600 (1 / ((n : ℝ) + 1)) (w214124 n) ∧ w805907 (1 / ((n : ℝ) + 1)) (w214124 n)

def w528014 : Prop := w015975 ∧ w528308 ∧ w376043 ∧ w456534 ∧ w901072 ∧ w575222 ∧ w527328
def w743876 : Prop := w123765 ∧ w090082

end w439130.v447140
