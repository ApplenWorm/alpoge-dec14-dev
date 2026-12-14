import P.M73592
import P.M53115
import P.M91011

noncomputable section

namespace w439130.v518328

open MvPolynomial NumberField Module Height w351061 V.w052580 V.w618655

variable (G G' : ℕ → ℕ)

def w106458 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ((P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, w854558 g (P.x ∘ T) (P.x b)) ∧ ∀ j, v992012 g (P.g j)) ∧
      m + k + N ≤ g ∧ ∀ i, w913216 g P.x (f i / P.w965591 (P.x ∘ T) ^ m)) →
    (∀ i (O : ValuationSubring P.K) (b : Fin (P.M + 1)), w556954 ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
      ∃ u : Fin P.n → P.K, P.w965591 u ≠ 0 ∧ f i / (P.x b ^ k * P.w965591 u ^ m) ∈ O ∧
        ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)) →
    (∀ i, v992012 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y →
      w536890 (G (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.w372658 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G (g + finrank ℚ F))

def w662710 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : w705092.w374723.w931289 d), g ≤ s ∧ G^[9] s ≤ G' g ∧
    X.w889322 s X.y ∧ w440010 X.y y ∧ ¬ w536890 (G^[9] s) (y ∘ X.T)

def v633830 : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (M + 1) → F), M + 2 ≤ g → y 0 = 1 →
  ∃ (s : ℕ) (X : w379801 M), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.v074912 s ∧ w440010 X.x y ∧ ¬ w536890 (G^[9] s) (y ∘ X.T)

def w723374 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M) (q : X.K), v999155 g B e p → X.v074912 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → w854558 g (X.x ∘ X.T) q → (∀ i, X.w884518 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y →
    w536890 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (v655071 B e y + Real.log |(discr F : ℝ)|) + (k + 1) * logHeight y + G (g + finrank ℚ F)

def w148162 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M) (q : X.K), v999155 g B e p → X.v074912 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.w884518 B m k (aeval X.x (p i) * q)) →
    ∃ (L : ℕ) (q' : X.K), 0 < L ∧ L ≤ G g ∧ q' ≠ 0 ∧ w854558 (G g) (X.x ∘ X.T) q' ∧
      ∀ i, X.w884518 B (m * L) ((k + 1) * L) (aeval X.x (p i) ^ L * q')

def w631774 : Prop := ∀ G G', w662710 G G' → v633830 G G'
def w335216 : Prop := ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → Lift G G' → v074912.v602443 G → w106458 G₀ → w723374 G'
def w213825 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w705092.Cone.w113038 G → w148162 G'
def w431317 : Prop := ∀ G G', Lift G G' → w723374 G → w148162 G → w040174 G'
def w276543 : Prop := ∀ G G₁ G', w767388 G → Lift G₁ G' → v074912.v602443 G → v633830 G G₁ → w040174 G →
  w237607 G'

end w439130.v518328
