import P.M65227
import P.M17540

noncomputable section

namespace w439130.w101341

open MvPolynomial NumberField Module Height V.w052580 V.w618655 v518328 w772194 w494928

variable {M r : ℕ}

def w402805 (X : w379801 M) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) ∧ X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O

def w932892 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1

def w166620 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : Prop := ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K),
  (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) ∧ ∀ i O b, w402805 X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation (f i) ≤ O.valuation (X.v542752 u) ^ m ∧ (w932892 X B O b → ∀ l, O.valuation (u l) = 1)

def w031865 : Prop := ∀ (M r N s d : ℕ) (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (k : Type) [Field k]
  [NumberField k] [Algebra k X.K] (g : Fin s → MvPolynomial (Fin N) k) (x : Fin N → X.K), 0 < X.n →
  v795747.w015583 g d x X.n → (∀ O b, w402805 X O b → w932892 X B O b → v795747.w193029 g d x O) → w166620 X B

def w173841 : Prop := w892421 → w031865

def w334217 : Prop := w031865 → ∀ (M r e : ℕ) (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), 0 < X.n →
  (∀ j, (B j).IsHomogeneous e) → w797244 X B e → w166620 X B

def w057328 (m₀ : ℕ → ℕ) : Prop := ∀ (M r : ℕ) (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  0 < X.n → (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → w166620 X B →
    ∃ f : Fin (X.n + 1) → X.K, (∀ i, X.w884518 B (m₀ X.n) 0 (f i)) ∧
      AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def w659887 (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  v999155 g B e ![] → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * v655071 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : w379801 M, 0 < X.n ∧ X.v074912 (G g) ∧ w440010 X.x y ∧
        (∀ ρ, v992012 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ w166620 X B

def w719066 : Prop := w930427 → v795747.w091438 → w031865 →
  ∀ G G', Lift G G' → w659887 G → w588208 G'

end w439130.w101341
