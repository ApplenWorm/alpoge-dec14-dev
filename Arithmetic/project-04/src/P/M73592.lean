import P.M56807
import P.M51105

noncomputable section

namespace w439130.v518328

open MvPolynomial NumberField Module Height IsDedekindDomain V.w052580 V.w618655

structure w379801 (M : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  x : Fin (M + 1) → K
  T : Fin n → Fin (M + 1)
  D : Basis (Fin n) K (Derivation ℚ K K)
  one : x 0 = 1
  top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  basis : IsTranscendenceBasis ℚ (x ∘ T)
  dual : ∀ i j, D i (x (T j)) = if i = j then 1 else 0

attribute [instance] w379801.field w379801.charZero

variable {M r : ℕ}

def w379801.v074912 (X : w379801 M) (g : ℕ) : Prop := ∀ b, w854558 g (X.x ∘ X.T) (X.x b)

def w379801.v542752 (X : w379801 M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i) / u i).det

def w379801.w884518 (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (f : X.K) : Prop :=
  ∀ (O : ValuationSubring X.K) (b : Fin (M + 1)), w556954 ℚ X.n O → X.x b ≠ 0 → (∀ i, X.x i / X.x b ∈ O) →
    ∃ u : Fin X.n → X.K, X.v542752 u ≠ 0 ∧ f / (X.x b ^ k * X.v542752 u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1)

def v655071 (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {F : Type} [Field F] [NumberField F]
    (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (aeval y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

def v999155 (g : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {N : ℕ}
    (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) : Prop :=
  M + r + N ≤ g ∧ (∀ j, (B j).IsHomogeneous (e j) ∧ v992012 g (B j)) ∧ ∀ i, v992012 g (p i)

variable (G : ℕ → ℕ)

def w040174 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M) (q : X.K), v999155 g B e p → X.v074912 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.w884518 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y →
    w536890 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (v655071 B e y + Real.log |(discr F : ℝ)|) + (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def w237607 : Prop := ∀ (g M r N : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (α β : ℝ), v999155 g B e p → 0 ≤ α → 0 ≤ β →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : w379801 M, 0 < X.n → w440010 X.x y → (∀ ρ, v992012 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      ∃ (j m k : ℕ) (q : X.K), 0 < j ∧ j + m + k ≤ g ∧ m ≤ α * j ∧ k ≤ β * j ∧ q ≠ 0 ∧
        ∀ i, X.w884518 B m k (aeval X.x (p i) ^ j * q)) →
    logHeight (fun i => aeval y (p i)) ≤
      α * (v655071 B e y + Real.log |(discr F : ℝ)|) + (β + 1 / (g + 1)) * logHeight y + G (g + finrank ℚ F)

def const : ℕ → ℕ := w126701^[24] fun b => ack (4 * b + 21) (b + 5)

def w451509 : Prop := Computable const ∧ w040174 const ∧ w237607 const

end w439130.v518328
