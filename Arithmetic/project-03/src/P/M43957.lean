module
public import P.M54826

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField

variable {g M : ℕ}

def w281611 (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def w935257 (hM : 0 < M) (k : ℕ) (c : w935068 g M) : w935068 g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def w566588 (M k : ℕ) (c : w935068 g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def w462566 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
        ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
          (∀ ζ : L, i ζ = w281611 M 1 → s ζ = w281611 M k) →
          ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), w137641 τ' ∧
            RingHom.ker ρ = w669031 L s τ' M σ (w566588 M k) ∧
            (fun c => w566588 M k c * w667951 M τ' (σ c)) = κ • (s ∘ y)

def w762149 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
        ∃ m₀ : w219925 L (w508860 hM ρ) g,
          ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
            (∀ ζ : L, i ζ = w281611 M 1 → s ζ = w281611 M k) →
            ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
            ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), w137641 τ' →
              RingHom.ker ρ = w669031 L s τ' M σ (w566588 M k) →
              (fun c => w566588 M k c * w667951 M τ' (σ c)) = κ • (s ∘ y) →
              ∀ᵐ z, w248793 hM m₀ s τ' σ (w566588 M k) z =
                κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def w100302 (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L) (κ : ℂ),
      w667951 M τ = κ • (i ∘ y) → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m₀ : w219925 L (w508860 hM ρ) g,
          (∀ᵐ z, w248793 hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          w929921 hM ρ y m₀ N₁

def w753870 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    w462566 g M hM ∧ w762149 g M hM ∧ w100302 g M hM N₁

def w785406 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    w484546 g M hM N₁

def w521969 : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (L : Type) [Field L] (i s : L →+* ℂ),
    (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    (∃ ζ : L, i ζ = w281611 M 1) ∧
      ∃ k : ℕ, Nat.Coprime k M ∧ ∀ ζ : L, i ζ = w281611 M 1 → s ζ = w281611 M k

def w702072 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : w935068 g M ≃ w935068 g M, ∀ c, σ c = w935257 hM k c

def w518047 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ),
    (∀ c : w935068 g M, ‖w566588 M k c‖ = 1) ∧
      (∀ c : w935068 g M, w935257 hM 1 c = c) ∧
      (∀ c : w935068 g M, w566588 M 1 c = 1)

def w854238 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
    w669031 L i τ M (Equiv.refl _) (fun _ => 1) = w798904 L i τ M

def w317068 : Prop :=
  w521969 → w702072 → w518047 → w854238 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), w462566 g M hM → w762149 g M hM →
      w100302 g M hM N₁ → w484546 g M hM N₁

def w006846 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i s : L →+* ℂ), ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (i a) = s a

def w011239 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), w137641 τ' ∧
        (fun c => w566588 M k c * w667951 M τ' (σ c)) = κ • (φ ∘ w667951 M τ) ∧
        ∀ P : MvPolynomial (w935068 g M) ℂ,
          (∀ z, eval (fun c => w304546 M τ z c) P = 0) ↔
            ∀ z, eval (fun c => w566588 M k c * w304546 M τ' z (σ c))
              (P.map (φ : ℂ →+* ℂ)) = 0

def w336986 : Prop :=
  w521969 → w006846 →
    ∀ (g M : ℕ) (hM : 0 < M), w011239 g M hM → w462566 g M hM

end w439130.w611278
