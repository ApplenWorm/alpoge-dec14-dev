module
public import P.M04729
public import P.M06731
public import P.M21423

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial IsDedekindDomain NumberField MeasureTheory

variable {g M : ℕ}

def w997552 (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) : Set (Fin g → ℂ) :=
  {z | ∃ p q : Fin g → ℝ, (∀ j, p j ∈ Set.Ico 0 r ∧ q j ∈ Set.Ico 0 r) ∧
    z = (fun j => (p j : ℂ)) + Matrix.mulVec τ fun j => (q j : ℂ)}

def w695093 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (fun j => (M : ℂ) * p j) + Matrix.mulVec τ fun j => (M : ℂ) * q j

def w483532 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) : Prop :=
  ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧ ∀ z ∈ w997552 τ' M \ Z, ∀ z' ∈ w997552 τ' M \ Z,
    z ≠ z' → ∃ c, w692027 s τ' σ ε ρ (ρ (X c) / ρ (X (w450659 hM))) z ≠
      w692027 s τ' σ ε ρ (ρ (X c) / ρ (X (w450659 hM))) z'

def w929921 {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (y : w935068 g M → L)
    (m₀ : w219925 L (w508860 hM ρ) g) (N₁ : ℕ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L' K']
    [Algebra (w508860 hM ρ) K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L (w508860 hM ρ) K'] (b : w935068 g M)
    (a : Fin (g + 1) → w935068 g M → L') (β : K'),
    y b ≠ 0 → w587932 hM ρ (a 0) ≠ (0 : K') → m₀.w876779 L' K' ≠ 0 →
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K'
        (w587932 hM ρ (a j.succ) / w587932 hM ρ (a 0))) =
      β • (algebraMap L K' (y b ^ 2) • m₀.w876779 L' K') →
    IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun w707046 : Fin (g + 1) × w935068 g M => algebraMap L' K' (a w707046.1 w707046.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) /
          w587932 hM ρ (a 0))))
      ((N₁ : K') * β)

def w035057 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (δ : ℕ) : Prop :=
  ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
    [Algebra (w508860 hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
    [IsScalarTower L (w508860 hM ρ) K''] (a : Fin (g + 1) → w935068 g M → L''),
    IntermediateField.adjoin L'' (Set.range (algebraMap (w508860 hM ρ) K'')) = ⊤ →
    AlgebraicIndependent L'' (fun j : Fin g =>
      w587932 hM ρ (a j.succ) / w587932 hM ρ (a 0) : Fin g → K'') →
    FiniteDimensional (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (w587932 hM ρ (a j.succ) / w587932 hM ρ (a 0) : K''))) K'' ∧
      Module.finrank (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (w587932 hM ρ (a j.succ) / w587932 hM ρ (a 0) : K''))) K'' ≤ δ

def w205369 {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (y : w935068 g M → L)
    (N₁ : ℕ) : Prop :=
  ∃ m₀ : w219925 L (w508860 hM ρ) g, w929921 hM ρ y m₀ N₁ ∧
    ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
      (ε : w935068 g M → ℂ) (κ : ℂ), w137641 τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
      RingHom.ker ρ = w669031 L s τ' M σ ε ∧
      (fun c => ε c * w667951 M τ' (σ c)) = κ • (s ∘ y) ∧
      ∀ᵐ z, w248793 hM m₀ s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def w484546 (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        w211016 L i τ M →
        ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁) (i₁ : L₁ →+* ℂ),
          i₁.comp (algebraMap L L₁) = i ∧ Module.finrank L L₁ ≤ 4 ∧
          ∀ (F₁ : Type) [Field F₁] [Algebra L₁ F₁]
            (ρ₁ : MvPolynomial (w935068 g M) L₁ →ₐ[L₁] F₁), w099430 L₁ i₁ τ M F₁ ρ₁ →
            w205369 hM ρ₁ (algebraMap L L₁ ∘ y) N₁

def w070969 (g M : ℕ) (b₀ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    b₀ ≤ (⨆ c, ‖w667951 M τ c‖) ^ 4 * (τ.map Complex.im).det

def w073470 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ), w137641 τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = w669031 L s τ' M σ ε →
          ∀ k : w508860 hM ρ, (∃ c : ℂ, ∀ᵐ z, w692027 s τ' σ ε ρ (k : F) z = c) →
            k ∈ Set.range (algebraMap L (w508860 hM ρ))

def w837310 (g M : ℕ) (hM : 0 < M) (δ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → w035057 hM ρ δ

def w089519 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ), w137641 τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = w669031 L s τ' M σ ε → w483532 hM ρ s τ' σ ε

def w761930 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N₁ δ : ℕ) (b₀ : ℝ), 0 < N₁ ∧ 0 < b₀ ∧ w484546 g M hM N₁ ∧
      w070969 g M b₀ ∧ w073470 g M hM ∧
      w837310 g M hM δ ∧ w089519 g M hM

def w897726 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ),
    w137641 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ' M σ ε →
    ∀ a : L, ∀ᵐ z, w692027 s τ' σ ε ρ (algebraMap L F a) z = s a

def w979603 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ)
    (m m' : w219925 L (w508860 hM ρ) g) (e : w508860 hM ρ),
    w137641 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ' M σ ε →
    w219925.v489398 m = e • w219925.v489398 m' →
    ∀ᵐ z, w248793 hM m s τ' σ ε z =
      w692027 s τ' σ ε ρ (e : F) z * w248793 hM m' s τ' σ ε z

def w904817 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ)
    (m : w219925 L (w508860 hM ρ) g) (c : ℂ),
    w137641 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ' M σ ε →
    w483532 hM ρ s τ' σ ε → (∀ᵐ z, w248793 hM m s τ' σ ε z = c) →
    ENNReal.ofReal (τ'.map Complex.im).det * (‖c‖₊ : ENNReal) ^ 2 ≤ m.w484065 s

def w572592 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ)
    (m : w219925 L (w508860 hM ρ) g),
    w137641 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ' M σ ε →
    w483532 hM ρ s τ' σ ε → m.v703907 → ∃ c : ℂ, ∀ᵐ z, w248793 hM m s τ' σ ε z = c

def w151347 : Prop :=
  ∀ (g : ℕ) (P Q : (Fin g → ℂ) → ℂ), Differentiable ℂ P → Differentiable ℂ Q → (∀ᵐ z, Q z ≠ 0) →
    (∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤) →
    ∃ H : (Fin g → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ z, P z = H z * Q z

def w044985 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ)
    (m : w219925 L (w508860 hM ρ) g),
    w137641 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ' M σ ε →
    w483532 hM ρ s τ' σ ε → m.v703907 →
    ∃ P Q : (Fin g → ℂ) → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ (∀ᵐ z, Q z ≠ 0) ∧
      (∀ᵐ z, w248793 hM m s τ' σ ε z = P z / Q z) ∧
      (∀ p q, ∀ᵐ z, P (z + w695093 τ' M p q) * Q z =
        P z * Q (z + w695093 τ' M p q)) ∧
      ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤

def w786456 : Prop :=
  w151347 → w044985 → w572592

def w678518 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ)
    (m m₀ : w219925 L (w508860 hM ρ) g) (c₀ : ℂ),
    w137641 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ' M σ ε →
    w483532 hM ρ s τ' σ ε →
    (∀ k : w508860 hM ρ, (∃ c : ℂ, ∀ᵐ z, w692027 s τ' σ ε ρ (k : F) z = c) →
      k ∈ Set.range (algebraMap L (w508860 hM ρ))) →
    c₀ ≠ 0 → (∀ᵐ z, w248793 hM m₀ s τ' σ ε z = c₀) → m.v703907 →
    ∃ a : L, a ≠ 0 ∧ w219925.v489398 m = algebraMap L (w508860 hM ρ) a • w219925.v489398 m₀

def w910744 : Prop :=
  w979603 → w572592 → w678518

def w258057 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (y : w935068 g M → L) (a : L) (κ : ℂ) (b₀ : ℝ)
    (A : ENNReal), a ≠ 0 → 0 < b₀ → (∀ c, ‖ε c‖ = 1) →
    (fun c => ε c * w667951 M τ' (σ c)) = κ • (s ∘ y) →
    b₀ ≤ (⨆ c, ‖w667951 M τ' c‖) ^ 4 * (τ'.map Complex.im).det → A ≠ ⊤ →
    ENNReal.ofReal (τ'.map Complex.im).det *
        (‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖₊ : ENNReal) ^ 2 ≤ A →
    Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) ≤
      (1 / 2 : ℝ) * Real.log A.toReal

def w265787 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m m₀ : w219925 L K g)
    (a : L) (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L K K'],
    w219925.v489398 m = algebraMap L K a • w219925.v489398 m₀ →
    m.w876779 L' K' = algebraMap L K' a • m₀.w876779 L' K'

def w512191 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : w935068 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (m m₀ : w219925 L (w508860 hM ρ) g) (a : L) (N₁ δ : ℕ),
    ρ (X (w450659 hM)) ≠ 0 → y ≠ 0 → a ≠ 0 → 0 < N₁ → w929921 hM ρ y m₀ N₁ →
    w035057 hM ρ δ →
    w219925.v489398 m = algebraMap L (w508860 hM ρ) a • w219925.v489398 m₀ →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
      (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (w508860 hM ρ) K']
      [IsScalarTower L L' K'] [IsScalarTower L (w508860 hM ρ) K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom L (w508860 hM ρ) K') (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap (w508860 hM ρ) K')) = ⊤ →
      w886516 w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        (m.w588572 w w' O).Nonempty ∧ ∀ t ∈ m.w588572 w w' O,
          Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
            Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t

def w847451 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → w205369 hM ρ y N₁ →
        ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∃ a : L, a ≠ 0 ∧
            (∀ w : HeightOneSpectrum (𝓞 L),
              ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.w229363 w) ∧
            ∀ s : L →+* ℂ,
              ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s)

def w928159 : Prop :=
  w158056 → w299788 → w155043 → w108878 → w265787 →
    w512191

def w573904 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (i₁ : L₁ →+* ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
    w137641 τ → i₁.comp (algebraMap L L₁) = i → w099430 L i τ M F ρ →
    w211016 L i τ M →
    (∀ k : w508860 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (w508860 hM ρ))) →
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra L₁ F₁)
      (ρ₁ : MvPolynomial (w935068 g M) L₁ →ₐ[L₁] F₁)
      (φ : w508860 hM ρ →+* w508860 hM ρ₁),
      w099430 L₁ i₁ τ M F₁ ρ₁ ∧ w211016 L₁ i₁ τ M ∧
        w765773 (algebraMap L L₁) (algebraMap L (w508860 hM ρ))
          (algebraMap L₁ (w508860 hM ρ₁)) φ

def w592138 : Prop :=
  ∀ (L L₁ : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁] (ι : Type)
    [Fintype ι] (y : ι → L),
    Height.logHeight (algebraMap L L₁ ∘ y) = Module.finrank L L₁ * Height.logHeight y

end w439130.w611278
