module
public import P.M43957
public import P.M38986

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField

def w221435 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      w809394 M γ → w137641 τ →
        w798904 ℂ (RingHom.id ℂ) (w004090 γ τ) M = w798904 ℂ (RingHom.id ℂ) τ M

def w155914 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (x : ℂ),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → φ x = x) → x ∈ Set.range i

def w905998 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (ι : Type) [Fintype ι]
    (I : Ideal (MvPolynomial ι ℂ)),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) →
      I ≤ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I)

def w127316 : Prop :=
  w155914 → w905998

def w319825 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w667951 M τ ≠ 0

def w470848 : Prop :=
  w712227 → w319825

def w589240 : Prop :=
  w319825 →
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → w011239 g M hM) →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w923195 g M) →
    w221435 → w905998 → w630291

end w439130.w611278
