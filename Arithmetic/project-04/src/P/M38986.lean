module
public import P.M01925
public import P.M54826
public import P.M60445

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField MeasureTheory

def w969134 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
        ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
          (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ), w137641 τ' →
          (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = w669031 L s τ' M σ ε →
          ∀ (n : ℕ) (r : Fin n → w508860 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
            (∀ᵐ z, ∑ j, c j * w692027 s τ' σ ε ρ ((r j : w508860 hM ρ) : F) z = 0) →
              ∃ e : Fin n → w508860 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
                ∑ j, e j * r j = 0

def w031275 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → w211016 L i τ M →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ k : w508860 hM ρ, IsAlgebraic L k →
          k ∈ Set.range (algebraMap L (w508860 hM ρ))

def w259669 : Prop :=
  w944295 → w521579 →
    ∀ (g M : ℕ) (hM : 0 < M), w969134 g M hM → w031275 g M hM →
      w073470 g M hM

def w062723 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        w798904 ℂ (RingHom.id ℂ) τ M ≤
          Ideal.map (MvPolynomial.map i) (w798904 L i τ M)

def w630291 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w062723 g M

def w963707 : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → w137641 τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (w935068 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (w352600 N τ z) G}) ≤ (k * N ^ 2) ^ g

def w036464 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ), w137641 τ →
      (w669031 ℂ (RingHom.id ℂ) τ M σ ε).IsPrime

def w781692 : Prop :=
  w944295 → w036464

def w821816 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ), 1 ≤ g → 2 ≤ M → 2 ∣ M → w137641 τ → (∀ c, ε c ≠ 0) →
      (∃ v : Fin (g + 1) →
          MvPolynomial (w935068 g M) ℂ ⧸ w669031 ℂ (RingHom.id ℂ) τ M σ ε,
        AlgebraicIndependent ℂ v) ∧
      ∀ v : Fin (g + 2) →
          MvPolynomial (w935068 g M) ℂ ⧸ w669031 ℂ (RingHom.id ℂ) τ M σ ε,
        ¬ AlgebraicIndependent ℂ v

def w956754 : Prop :=
  w944295 → w940065 → w397741 → w963707 →
    w821816

def w863792 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    (P : Ideal (MvPolynomial ι L)) (i s : L →+* ℂ),
      (Ideal.map (MvPolynomial.map i) P).IsPrime → (Ideal.map (MvPolynomial.map s) P).IsPrime

def w738471 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P Q : Ideal (MvPolynomial ι ℂ)) (n : ℕ), P.IsPrime → Q.IsPrime →
    P ≤ Q → (∃ v : Fin n → MvPolynomial ι ℂ ⧸ Q, AlgebraicIndependent ℂ v) →
    (∀ v : Fin (n + 1) → MvPolynomial ι ℂ ⧸ P, ¬ AlgebraicIndependent ℂ v) → P = Q

def w726374 : Prop :=
  w036464 → ∀ (g M : ℕ) (hM : 0 < M), w031275 g M hM

def w780430 : Prop :=
  w944295 → w521579 → w036464 → w821816 →
    w863792 → w738471 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      w969134 g M hM

def w201738 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), w969134 0 M hM

def w449063 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → w969134 g M hM) →
    w630291 → w796956

end w439130.w611278
