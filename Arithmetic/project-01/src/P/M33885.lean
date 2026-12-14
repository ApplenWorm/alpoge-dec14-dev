module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def w200916 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w935068 g M ⊕ w935068 g M → ℂ :=
  Sum.elim (w667951 M τ) fun c => w304546 M τ z c

def w039096 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ) (z : Fin g → ℂ) :
    w935068 g M ⊕ w935068 g M → ℂ :=
  Sum.elim (fun c => ε c * w667951 M τ (σ c)) fun c => ε c * w304546 M τ z (σ c)

def w906431 (g M : ℕ) : w935068 g M ⊕ w935068 g M → ℕ :=
  Sum.elim (fun _ => 1) fun _ => 0

def w101779 (g M : ℕ) : w935068 g M ⊕ w935068 g M → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

def w002600 {R : Type} [CommSemiring R]
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) R) (d e : ℕ) : Prop :=
  P.IsWeightedHomogeneous (w906431 g M) d ∧
    P.IsWeightedHomogeneous (w101779 g M) e

def w169616 (M : ℕ) (I : Option (Fin g) → w935068 g M) (b : w935068 g M)
    (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z : Fin g → ℂ,
    eval (w200916 M τ z) B * w938599 M τ z I =
      (2 * Real.pi * Complex.I) ^ g * eval (w200916 M τ z) A * w667951 M τ b ^ 2 *
        w304546 M τ z (I none) ^ (g + 1)

def w372678 {L : Type} [Field L] (y : w935068 g M → L)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) L) :
    MvPolynomial (w935068 g M) L :=
  aeval (Sum.elim (fun c => MvPolynomial.C (y c)) X) P

def w522669 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (I : Option (Fin g) → w935068 g M) (b : w935068 g M),
      w667951 M τ b ≠ 0 → (∃ z, w938599 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) (d e : ℕ),
        w002600 A d e ∧ w002600 B d e ∧ w169616 M I b A B ∧
          ∃ z, eval (w200916 M τ z) B ≠ 0 ∧ w938599 M τ z I ≠ 0

def w257018 (g M : ℕ) : Prop :=
  0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (I : Option (Fin g) → w935068 g M) (b : w935068 g M)
      (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) (d e : ℕ),
      w002600 A d e → w002600 B d e → w169616 M I b A B →
      ∀ z, eval (w200916 M τ z) B ≠ 0 → w938599 M τ z I ≠ 0 →
      ∃ A' B' : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ,
        (∀ m, A'.coeff m ∈ w101956 M) ∧ (∀ m, B'.coeff m ∈ w101956 M) ∧
        w002600 A' d e ∧ w002600 B' d e ∧ w169616 M I b A' B' ∧
          eval (w200916 M τ z) B' ≠ 0

def w603430 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (I : Option (Fin g) → w935068 g M) (b : w935068 g M),
      w667951 M τ b ≠ 0 → (∃ z, w938599 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ w101956 M) ∧ (∀ m, B.coeff m ∈ w101956 M) ∧
        w002600 A d e ∧ w002600 B d e ∧ w169616 M I b A B ∧
          ∃ z, eval (w200916 M τ z) B ≠ 0 ∧ w938599 M τ z I ≠ 0

def w809375 : Prop :=
  w522669 → (∀ g M : ℕ, w257018 g M) → w603430

def w818856 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ (I : Option (Fin g) → w935068 g M) (b : w935068 g M)
      (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ),
      (∀ m, A.coeff m ∈ w101956 M) → (∀ m, B.coeff m ∈ w101956 M) →
      w169616 M I b A B →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ' → ∀ z : Fin g → ℂ,
        eval (w039096 M τ' σ (w566588 M k) z) (B.map (φ : ℂ →+* ℂ)) *
            ((∏ s, w566588 M k (I s)) * w938599 M τ' z (σ ∘ I)) =
          (2 * Real.pi * Complex.I) ^ g *
            eval (w039096 M τ' σ (w566588 M k) z) (A.map (φ : ℂ →+* ℂ)) *
            (w566588 M k b * w667951 M τ' (σ b)) ^ 2 *
            (w566588 M k (I none) * w304546 M τ' z (σ (I none))) ^ (g + 1)

def w459086 : Prop :=
  ∀ (g : ℕ) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ),
    (∀ s, DifferentiableAt ℂ (f s) z) → f none z ≠ 0 →
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1)).det *
        f none z ^ (g + 1) =
      (Matrix.of fun s t : Option (Fin g) =>
        t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)).det

def w240302 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ),
    w137641 τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = w669031 L s τ' M σ ε →
    ∀ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 →
      (∀ᵐ z, w029429 s τ' σ ε Q z ≠ 0) ∧
      (∀ᵐ z, w692027 s τ' σ ε ρ (ρ P / ρ Q) z =
        w029429 s τ' σ ε P z / w029429 s τ' σ ε Q z) ∧
      ∀ᵐ z, fderiv ℂ (w692027 s τ' σ ε ρ (ρ P / ρ Q)) z =
        fderiv ℂ (fun w => w029429 s τ' σ ε P w / w029429 s τ' σ ε Q w) z

def w127723 : Prop := w944295 → w521579 → w240302

def w493425 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → w137641 τ →
    ∀ c : w935068 g M, ∃ z, w304546 M τ z c ≠ 0

def w222576 : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (S : Finset K),
    IntermediateField.adjoin L (S : Set K) = ⊤ → ∀ (x : Fin g → K) (f : K),
      IsTranscendenceBasis L x → f ≠ 0 →
        ∃ m : w219925 L K g, (∀ j, (m.coord j : K) = x j) ∧ (m.coeff : K) = f

def w238015 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), w099430 L i τ M F ρ →
      ρ (X (w450659 hM)) ≠ 0 →
      w798904 ℂ (RingHom.id ℂ) τ M ≤
        Ideal.map (MvPolynomial.map i) (w798904 L i τ M) →
      ∀ I : Option (Fin g) → w935068 g M, (∃ z, w938599 M τ z I ≠ 0) →
        ∃ x : Fin g → w508860 hM ρ,
          (∀ j, (x j : F) = ρ (X (I (some j))) / ρ (X (I none))) ∧ IsTranscendenceBasis L x

def w583392 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : w935068 g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (b : w935068 g M)
    (A B : MvPolynomial (w935068 g M) L) (e : ℕ) (x : Fin g → w508860 hM ρ),
    A.IsHomogeneous e → B.IsHomogeneous e → ρ A ≠ 0 → ρ B ≠ 0 → y b ≠ 0 →
    ρ (X (w450659 hM)) ≠ 0 → IsTranscendenceBasis L x →
    ∃ m : w219925 L (w508860 hM ρ) g,
      (∀ j, (m.coord j : w508860 hM ρ) = x j) ∧
      ((m.coeff : w508860 hM ρ) : F) = ρ B / (ρ A * algebraMap L F (y b ^ 2))

def w195870 : Prop := w222576 → w583392

def w098569 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : w935068 g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (m : w219925 L (w508860 hM ρ) g) (I : Option (Fin g) → w935068 g M)
    (b : w935068 g M) (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) L)
    (d e : ℕ) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ) (κ : ℂ),
    w002600 A d e → w002600 B d e → y b ≠ 0 → κ ≠ 0 →
    ρ (w372678 y A) ≠ 0 → ρ (X (I none)) ≠ 0 →
    (∀ j, ((m.coord j : w508860 hM ρ) : F) = ρ (X (I (some j))) / ρ (X (I none))) →
    ((m.coeff : w508860 hM ρ) : F) =
      ρ (w372678 y B) / (ρ (w372678 y A) * algebraMap L F (y b ^ 2)) →
    w137641 τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = w669031 L s τ' M σ ε →
    (fun c => ε c * w667951 M τ' (σ c)) = κ • (s ∘ y) →
    (∀ z, eval (w039096 M τ' σ ε z) (B.map s) *
          ((∏ t, ε (I t)) * w938599 M τ' z (σ ∘ I)) =
        (2 * Real.pi * Complex.I) ^ g * eval (w039096 M τ' σ ε z) (A.map s) *
          (ε b * w667951 M τ' (σ b)) ^ 2 *
          (ε (I none) * w304546 M τ' z (σ (I none))) ^ (g + 1)) →
    ∀ᵐ z, w248793 hM m s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def w227027 : Prop := w240302 → w459086 → w944295 → w098569

def w947692 : Prop :=
  ∀ (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (ζ : L), i ζ = w281611 M 1 →
    ∀ x ∈ w101956 M, x ∈ i.range

def w506947 : Prop :=
  w603430 → (∀ (g M : ℕ) (hM : 0 < M), w818856 g M hM) →
    w583392 → w098569 → w238015 → w630291 →
    w493425 → w947692 → w521969 → w006846 →
    w006818 → w446931 → w518047 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → w762149 g M hM

end w439130.w611278
