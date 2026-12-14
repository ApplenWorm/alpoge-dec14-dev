import P.M93700
import P.M87475
import P.M08498
import P.M55803

noncomputable section

namespace w439130.w680124

open MvPolynomial NumberField Module Height V.w052580 V.w618655 v518328 w772194 w494928

def w504285 : Prop := ∀ (M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M) (f : Fin (X.n + 1) → X.K),
  0 < X.n → 0 < m → (∀ i, X.w884518 B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
    w329431 X B ((X.n * m) ^ X.n)

def w057328 (m₀ : ℕ → ℕ) : Prop := ∀ (M : ℕ) (X : w379801 M), 0 < X.n → w824234.w206673 X.K →
  ∃ f : Fin (X.n + 1) → X.K, (∀ i, w402975.v703907 X (m₀ X.n) (f i)) ∧
    AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def w872232 : Prop := ∀ (M : ℕ) (X : w379801 M), w776944 ℚ X.K X.n → w824234.w206673 X.K

def w039833 : Prop := w282382 → w613402 → w824234.w037448 → w872232

def w659887 (G : ℕ → ℕ) : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
  y 0 = 1 → logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : w379801 M, 0 < X.n ∧
    X.v074912 (G g) ∧ w440010 X.x y ∧ (∀ ρ, v992012 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ w824234.w206673 X.K

def w274459 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N), w450912 S → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → w824234.w206673 (IntermediateField.adjoin k (Set.range y))

def w469704 : Prop := w197764 → w824234.w037448 → w274459

def w719066 : Prop := w824234.w037448 → w824234.w975080 → w274459 →
  ∀ G, w659887 G → w588208 fun g => G (g + 1)

end w439130.w680124
