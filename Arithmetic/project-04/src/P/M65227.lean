import P.M39369
import P.M53518

noncomputable section

namespace w439130.w101341

open MvPolynomial NumberField Module Height V.w052580 V.w618655 v518328 w772194 w494928

def w797244 {M r : ℕ} (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  v795747.w015583 (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n

variable (G : ℕ → ℕ)

def w535252 : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M),
  v999155 g B (fun _ => e) ![] → X.v074912 g → (∃ j, aeval X.x (B j) ≠ 0) → w797244 X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y → w536890 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * v655071 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w062880 : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), v999155 g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * v655071 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : w379801 M, 0 < X.n ∧ X.v074912 (G g) ∧ w440010 X.x y ∧
        (∀ ρ, v992012 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ w797244 X B e

def w588208 : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, w232148 g (a i) (E i)) → (∀ j, w232148 g e (B j)) → w232148 t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), w536890 g ![(θ : F)] →
    w910908 (v439092 (σ θ) E B) {x | v080867 (σ θ) x h = 0} → ∀ y ∈ v439092 (θ : F) E B, v080867 (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * v064836 (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w206673 : Prop := w535252 fun g => ack 19 (g + 5)

def w733592 : Prop := w062880 fun g => ack 21 (g + 5)

def w772194 : Prop := w588208 fun g => ack 21 (g + 5)

end w439130.w101341
