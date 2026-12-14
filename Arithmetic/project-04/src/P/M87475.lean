import P.M44345
import P.M53115
import P.M19499

noncomputable section

namespace w439130.w494928

open MvPolynomial NumberField Module Height V V.w618655 v518328 w772194 w705092.Cone w705092.w374723

variable {M r : ℕ}

def w329431 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (v : ℕ) : Prop := ∀ L : ℕ,
  ∃ (m i t : ℕ) (f : Fin t → X.K), L * (i + 1) ≤ m ∧ LinearIndependent ℚ f ∧ (∀ a, X.w884518 B m i (f a)) ∧
    m ^ X.n ≤ v * t

def w133511 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (u : ℕ) : Prop := ∃ a : ℕ,
  ∀ (m i t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f → (∀ a, X.w884518 B m i (f a)) → t ≤ u * (m + i + a) ^ X.n

def w333800 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (c : ℝ) : Prop :=
  ∃ (k : IntermediateField ℚ X.K) (σ : k →+* ℂ), Algebra.IsAlgebraic ℚ k ∧ v665907 {y : v506607 (M + 1) | y ≠ 0 ∧
    (∀ (ρ : MvPolynomial (Fin (M + 1)) k) (e : ℕ), ρ.IsHomogeneous e → aeval X.x ρ = 0 → eval₂ σ y ρ = 0) ∧
      ∃ j, aeval y (B j) ≠ 0} c

def w612383 {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (e : ℕ) (f : K) : Prop :=
  IsIntegral (ring τ) f ∧ ∀ l O, w900403 τ l O → f / τ l ^ e ∈ O

def w174838 : Prop := ∀ (n : ℕ) (X : w523590 n), ∃ a : ℕ, ∀ (e t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f →
  (∀ i, w612383 X.τ e (f i)) → t ≤ finrank (IntermediateField.adjoin ℚ (Set.range X.τ)) X.K * (e + a) ^ n

def v622112 : Prop := ∀ (g M : ℕ) (X : w379801 M), X.v074912 g →
  finrank (IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))) X.K ≤ g ^ (M + 1)

def v093109 : Prop := ∀ (M r u v : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M), w329431 X B v →
  w133511 X B u → X.w374723 B (2 * (2 * M + 3) ^ ((M + 1) * u * v * 3 ^ X.n + 1)) 0 X.x

def w000947 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M),
  1 ≤ g * w927390 X B → w329431 X B (2 * g * X.n.factorial)

variable (G : ℕ → ℕ)

def w865603 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : w379801 M),
  v999155 g B e ![] → X.v074912 g → (∃ j, aeval X.x (B j) ≠ 0) → ∃ c ≠ (0 : X.K), ∀ m i f, X.w884518 B m i f →
    w612383 (X.x ∘ X.T) (G g * (m + i)) (c ^ (m + i) * f)

def w382627 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : w379801 M),
  v999155 g B e ![] → X.v074912 g → (∃ j, aeval X.x (B j) ≠ 0) → w133511 X B (G g)

def w806540 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : w379801 M),
  v999155 g B e ![] → X.v074912 g → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → w333800 X B g → w329431 X B (G g)

def w402728 (Q : ∀ {M r : ℕ}, ℕ → w379801 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), v999155 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : w379801 M, 0 < X.n → w440010 X.x y → (∀ ρ, v992012 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) → Q g X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + v655071 B e y + Real.log |(discr F : ℝ)|)

def w501344 : Prop := w850248.w657585 → w174838
def w982618 : Prop := w850248.w657585 → w609333 → ∀ G G', Lift G G' → v074912.v602443 G → w438379 G →
  v462320 G → w865603 G'
def w138651 : Prop := w174838 → v622112 → ∀ G G', Lift G G' → w865603 G → w382627 G'
def w661734 : Prop := w915377 → ∀ G G', Lift G G' → (w402728 G fun g X B => w333800 X B g) → w640991 G'

end w439130.w494928
