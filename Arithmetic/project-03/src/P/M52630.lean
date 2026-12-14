module
public import P.M43957

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def w978366 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ) (z : Fin g → ℂ) :
    w935068 g M → ℂ :=
  fun c => ε c * w304546 M τ z (σ c)

def w297811 {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) : Prop :=
  ∀ p : w935068 g M → ℂ, p ≠ 0 → (∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0) →
    ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ p = κ • w978366 M τ σ ε z

def w350999 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
    (m : w219925 L (w508860 hM ρ) g) : Prop :=
  (∀ c, w944897 hM ρ c ∈ m.ring) ∧
    ∀ r ∈ m.ring, ∃ (d : ℕ) (A B : MvPolynomial (w935068 g M) L), A.IsHomogeneous d ∧
      B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ ((r : w508860 hM ρ) : F) = ρ A / ρ B ∧
      ∃ β ∈ m.ring, ((β : w508860 hM ρ) : F) = ρ (X (w450659 hM)) ^ d / ρ B

def w580449 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), w137641 τ →
    MeasurableSet (w997552 τ r) ∧ volume (w997552 τ r) < ⊤

def w665666 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → w137641 τ → ∀ u : Fin g → ℂ,
    ∃ p q : Fin g → ℤ, u + w695093 τ M p q ∈ w997552 τ M

def w559888 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ), 0 < M → w137641 τ → ∀ (u : Fin g → ℂ) (p q : Fin g → ℤ),
    ∃ e : ℂ, e ≠ 0 ∧ w978366 M τ σ ε (u + w695093 τ M p q) =
      e • w978366 M τ σ ε u

def w701178 : Prop :=
  ∀ (g : ℕ) (U A : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
    IsOpen U → MeasurableSet A → DifferentiableOn ℂ X U → ContinuousOn H U →
    ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
      ∫⁻ u in U ∩ A, (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 * (‖H u‖₊ : ENNReal) ^ 2

def w572635 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ), (∀ a, φ (i a) = s a) →
    (∀ P : MvPolynomial (w935068 g M) ℂ,
      (∀ z, eval (fun c => w304546 M τ z c) P = 0) ↔
        ∀ z, eval (w978366 M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    w798904 L i τ M = w669031 L s τ' M σ ε ∧
      ∀ (y : w935068 g M → L) (w568087 κ₁ : ℂ), w667951 M τ = w568087 • (i ∘ y) →
        (fun c => ε c * w667951 M τ' (σ c)) = κ₁ • (φ ∘ w667951 M τ) →
        (fun c => ε c * w667951 M τ' (σ c)) = (κ₁ * φ w568087) • (s ∘ y)

def w581919 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ), (∀ c, ε c ≠ 0) → (∀ a, φ (i a) = s a) →
    w211016 L i τ M →
    (∀ P : MvPolynomial (w935068 g M) ℂ,
      (∀ z, eval (fun c => w304546 M τ z c) P = 0) ↔
        ∀ z, eval (w978366 M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    (∀ p : w935068 g M → ℂ, p ≠ 0 →
      (∀ P ∈ w798904 ℂ (RingHom.id ℂ) τ' M, eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * w304546 M τ' z c) →
    ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
      w099430 L i τ M F ρ → w297811 ρ s τ' σ ε

def w064101 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (v : w935068 g M → ℂ) (κ : ℂ) (b₀ : ℝ), 0 < b₀ →
    (∀ c, ‖ε c‖ = 1) → b₀ ≤ (⨆ c, ‖w667951 M τ c‖) ^ 4 * (τ.map Complex.im).det →
    (fun c => ε c * w667951 M τ (σ c)) = κ • v → κ ≠ 0

def w663668 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), ρ (X (w450659 hM)) ≠ 0 →
    ∀ m : w219925 L (w508860 hM ρ) g,
      ∃ m' : w219925 L (w508860 hM ρ) g, m.ring ≤ m'.ring ∧
        (∀ j, (m.coord j : w508860 hM ρ) = m'.coord j) ∧
        (m.coeff : w508860 hM ρ) = m'.coeff ∧ w350999 hM m'

def w944008 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (m : w219925 L (w508860 hM ρ) g),
    w137641 τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    w297811 ρ s τ σ ε → w350999 hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ DifferentiableOn ℂ X U ∧ DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = w248793 hM m s τ σ ε u) ∧
      ∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ w997552 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2

def w806100 : Prop :=
  w665666 → w559888 → w944008

def w787462 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (m : w219925 L (w508860 hM ρ) g) (c : ℂ),
    w137641 τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    w297811 ρ s τ σ ε → w350999 hM m →
    (∀ᵐ z, w248793 hM m s τ σ ε z = c) →
    m.w484065 s ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (w997552 τ M)

def w576517 : Prop :=
  w580449 → w701178 → w944008 → w787462

def w023661 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 0 M) L →ₐ[L] F), ρ (X (w450659 hM)) ≠ 0 →
    ∃ m : w219925 L (w508860 hM ρ) 0, m.v703907

def w812175 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∃ m : w219925 L (w508860 hM ρ) g, m.v703907

def w558099 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∃ m : w219925 L (w508860 hM ρ) g,
          m.v703907 ∧ ∃ h : ℝ, m.w309385 = (h : EReal)

end w439130.w611278
