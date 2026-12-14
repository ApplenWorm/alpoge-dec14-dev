module
public import P.M16864
public import P.M62944
public import P.M84769

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial Complex

def w399937 : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ y : w935068 g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (w935068 g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (w352600 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • w352600 2 τ z

def w987017 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w137641 τ' →
      (∀ p q, w807951 2 τ τ' (w030968 τ M p q) (w030968 τ' M p q)) →
        ∀ z, ∃ z', w807951 2 τ τ' z z'

def w221487 : Prop :=
  w903409 → w252866 → w399937 → w987017

def w009592 : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), w137641 τ → w137641 τ' →
    (∀ z, ∃ z', w807951 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, w807951 2 τ τ' z (R *ᵥ z + b)

def w417626 : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), w137641 τ → w137641 τ' →
    (∀ z, w807951 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        w352600 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • w352600 2 τ z

def w920101 : Prop :=
  w962391 → w252866 → w891226 →
    w940065 → w058097 → w417626

def w455215 : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → w137641 τ → w137641 τ' →
    (∀ z, w807951 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ w030968 τ M p q + b = w030968 τ' M p q + ((2 : ℕ) : ℂ) • w778996 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      w823174 (M * 2) γ ∧ τ' = w004090 γ τ

def w972006 : Prop :=
  w940065 → w252866 → w417626 →
    w455215

def w285509 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M), 0 < M → 2 ∣ M →
    w137641 τ → ∃ c', w244907 M 2 c c' ∧ w667951 M τ c' ≠ 0

def w432148 : Prop :=
  w252866 → w285509

def w130857 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w137641 τ' → w760747 M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        w823174 (M * 2) γ ∧ τ' = w004090 γ τ

def w467918 : Prop :=
  w906586 → w987017 → w009592 →
    w891226 → w455215 → w130857

def w702094 : Prop :=
  w130857 → w346288 → w285509 →
    w566916

def w747408 : Prop :=
  w130857 → w346288 → w285509 →
    w252866 → w680413 → w502277 →
      w882390

def w003043 : Prop :=
  w130857 → w680413 → w756212 →
    w285509 → w912035

def w218138 : Prop :=
  w680413 → w252866 → w235713

def w941626 : Prop :=
  w031885 → w446931 → w545736 → w252866 →
    w566916 → w518047 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      w403209 g M hM → w280386 g M hM

def w719317 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w610492 g M

end w439130.w611278
