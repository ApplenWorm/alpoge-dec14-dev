import P.M73592

noncomputable section

namespace w439130.v518328

open MvPolynomial NumberField Module Height V.w618655

variable {M r N : ℕ}

def w379801.w374723 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (v : Fin N → X.K) : Prop :=
  ∃ (s : ℕ) (q : X.K), 0 < s ∧ q ≠ 0 ∧ ∀ i, X.w884518 B (m * s) (k * s) (v i ^ s * q)

def w379801.w955250 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (a b : ℕ) (v : Fin N → X.K) : Prop :=
  ∀ t, X.w374723 B (a * t) (b * t + 1) fun i => v i ^ t

def v570895 : Prop := ∀ (M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : w379801 M)
  (v : Fin N → X.K), (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → X.w374723 B m k v →
    ∃ q ≠ (0 : X.K), ∀ i, X.w884518 B (m + 1) (k + (X.n + 1)) (v i * q)

variable (G : ℕ → ℕ)

def w072976 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M), v999155 g B e p → X.v074912 g → a + b ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → (X.w955250 B a b fun i => aeval X.x (p i)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y →
    w536890 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      (a + 1 / (g + 1) : ℝ) * (v655071 B e y + Real.log |(discr F : ℝ)|) + (b + 1 / (g + 1) : ℝ) * logHeight y +
        G (g + finrank ℚ F)

def w846225 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ), v999155 g B e p → a + b ≤ g →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : w379801 M, 0 < X.n → w440010 X.x y → (∀ ρ, v992012 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      X.w955250 B a b fun i => aeval X.x (p i)) →
    logHeight (fun i => aeval y (p i)) ≤ (a + 1 / (g + 1) : ℝ) * (v655071 B e y + Real.log |(discr F : ℝ)|) +
      (b + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def w960750 : Prop := Computable (w126701 const) ∧ w072976 (w126701 const) ∧ w846225 (w126701 const)

end w439130.v518328
