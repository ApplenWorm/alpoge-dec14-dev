import P.M39369
import P.M18323

noncomputable section

namespace w439130.w680124

open MvPolynomial NumberField Module Height V.w052580 V.w618655 v518328 w772194 w494928

def w097496 {M : ℕ} {R : Type} [CommRing R] (θ : R) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) :
    Set (Fin (M + 1) → R) := {y | y ≠ 0 ∧ ∀ P ∈ E, v080867 θ y P = 0}

variable (G : ℕ → ℕ)

def w175543 : Prop := ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : w379801 M)
  (f : Fin (X.n + 1) → X.K), v999155 g B e ![] → X.v074912 g → 0 < m → m ≤ g → (∃ j, aeval X.x (B j) ≠ 0) →
  (∀ i, X.w884518 B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y → w536890 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * v655071 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w535252 : Prop := ∀ (g M : ℕ) (X : w379801 M), M ≤ g → X.v074912 g → w776944 ℚ X.K X.n →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y → w536890 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w062880 : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
  logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : w379801 M, 0 < X.n ∧ X.v074912 (G g) ∧
    w440010 X.x y ∧ (∀ ρ, v992012 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ w776944 ℚ X.K X.n

def w588208 : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
  (∀ P ∈ E, ∃ a, w232148 g a P) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F), w536890 g ![θ] →
    ∀ y ∈ w097496 θ E, (w450912 (w097496 (σ θ) E) ∨ ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
      w232148 s a h ∧ v080867 θ y h ≠ 0 ∧ w910908 (w097496 (σ θ) E) {x | v080867 (σ θ) x h = 0}) →
      logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def v752461 : Prop := w175543 fun g => ack 19 (g + 5)

def w206673 : Prop := w535252 fun g => ack 19 (g + 5)

def w733592 : Prop := w062880 fun g => ack 21 (g + 5)

def w772194 : Prop := w588208 fun g => ack 21 (g + 6)

end w439130.w680124
