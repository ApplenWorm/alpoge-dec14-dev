module
public import P.M21204

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

def w372658 (r : ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l

def w832505 (S : Finset ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l

def w990363 (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def w680457 (n d : ℕ) (κ : ℝ) : Prop := w449064 n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def w285561 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → w206100 F x y ≠ 0 → C * (1 + Real.log (w859874 F)) ≤ Real.log (w696871 x y) →
    ((d : ℝ) - κ - 2 * β) * Real.log (w696871 x y) < w372658 (n - 1) (w206100 F x y)

def w095581 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, w680457 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w285561 n d κ β C F

def w213947 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w680457 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w285561 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w900647 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ w213947 fun n d t => C (n, d, t)

def w235207 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → w206100 F x y ≠ 0 →
    C * (1 + Real.log (w859874 F)) ≤ Real.log (w696871 x y) →
      ((d : ℝ) - κ - 2 * β) * Real.log (w696871 x y) < w832505 S (w206100 F x y) + ((n - 1 : ℕ) : ℝ) * w990363 S

def w964749 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, w680457 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w235207 n d κ β C F

def w178029 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w680457 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w235207 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w926441 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ w178029 fun n d t => C (n, d, t)

def w376432 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → w206100 F x y ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ (w206100 F x y).natAbs → l ∈ S) →
      Real.log (w696871 x y) < C * (1 + Real.log (w859874 F)) ∨
        ((d : ℝ) - κ - 2 * β) * Real.log (w696871 x y) < ((n - 1 : ℕ) : ℝ) * w990363 S

def w998432 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, w680457 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w376432 n d κ β C F

def w093200 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w680457 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w376432 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w452547 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ w093200 fun n d t => C (n, d, t)

def w589546 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (v804937 f) + w990363 S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def w708558 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, w589546 d ε C

def w066673 (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → w589546 d (1 / ((t : ℝ) + 1)) (C d t)

def w671083 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ w066673 fun d t => C (d, t)

def w760579 (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → C ≤ Real.log c →
    (c : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 / (3 - Real.sqrt 6) + ε)

def w023513 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, w760579 ε C

def w781762 (C : ℕ → ℕ) : Prop := ∀ t : ℕ, w760579 (1 / ((t : ℝ) + 1)) (C t)


theorem w904078 : w680457 2 3 (5 / 2) ∧ 2 * (1 / ((19 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) := by
  refine ⟨Or.inr ⟨rfl, ?_⟩, by norm_num⟩
  rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem w610865 :
    (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (1 : ℤ) 2 ∧ w206100 (X 0 * X 1 * (X 0 + X 1)) 1 2 = 6 := by
  refine ⟨((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)), isCoprime_one_left, ?_⟩
  norm_num [w206100]

end w439130.v447140
