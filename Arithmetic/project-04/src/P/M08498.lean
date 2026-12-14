import P.M73592

noncomputable section

namespace w439130.w402975

open MvPolynomial NumberField Module Height V.w052580 V.w618655 v518328

variable {M : ℕ}

def v882934 (X : w379801 M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i)).det

def v703907 (X : w379801 M) (m : ℕ) (f : X.K) : Prop := ∀ O : ValuationSubring X.K, w556954 ℚ X.n O →
  ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ v882934 X u ≠ 0 ∧ f / v882934 X u ^ m ∈ O

def w524132 (X : w379801 M) (m : ℕ) : Prop := ∃ q : X.K, q ≠ 0 ∧ ∀ i, v703907 X m (X.x i * q)

def v248950 (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ) (F : Type) [Field F] :
    Set (Fin (M + 1) → F) := {z | z 0 = 1 ∧ (∀ P ∈ E, aeval z P = 0) ∧ aeval z ρ ≠ 0}

variable (G : ℕ → ℕ)

def w156824 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M) (q : X.K), v999155 g B e p → X.v074912 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.w884518 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y →
    w536890 (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤ m * v655071 B e y +
      (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w858033 : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ),
  M ≤ g → (∀ P ∈ E, v992012 g P) → (∀ (F : Type) [Field F] [NumberField F], (v248950 E ρ F).Finite) →
  (∀ X : w379801 M, 2 ≤ X.n → X.x ∈ v248950 E ρ X.K → ∃ m ≤ g, w524132 X m) →
  ∀ (F : Type) [Field F] [NumberField F], ∀ y ∈ v248950 E ρ F,
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w451509 : Prop := (w156824 fun g => ack 18 (g + 5)) ∧ w858033 fun g => ack 20 (g + 5)

end w439130.w402975
