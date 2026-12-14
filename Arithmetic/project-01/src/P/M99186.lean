module
public import P.M39483
public import P.M06785
public import P.M10795

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open MvPolynomial

variable {g M : ℕ}

def w044248 (g M D : ℕ) : Prop :=
  ∀ I : Option (Fin g) → w935068 g M,
    ∃ q : Polynomial (MvPolynomial (w935068 g M ⊕ w935068 g M) ℚ), q.Monic ∧
      (∀ (k : ℕ) (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ),
        ((q.coeff k).coeff m).den ∣ D) ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), w137641 τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * w667951 M τ c)
            (fun c => (t : ℂ) * w304546 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) *
            (w938599 M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def w928964 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w610492 g M

def w205661 (L : ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    0 < D g M ∧ w044248 g M (D g M)

def w736942 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → 0 < N g M ∧ w100302 g M hM (N g M)

def w899470 : Prop :=
  ∀ g M D : ℕ, 0 < D → w044248 g M D → w220811 g M D

def w372048 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w100988 g M

def w664863 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w542819 g M

def w461961 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w145131 g M

def w073844 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w961956 g M

def w888892 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w219415 g M

def w534721 : Prop :=
  w628100 → w473748 → w454185 → w493425 →
    w944295 → w280551 → w446931 →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → w610492 g M → w100988 g M →
      w542819 g M → w145131 g M →
        w961956 g M

def w123585 : Prop :=
  w639254 → ∀ g M : ℕ, 0 < M → w100988 g M → w406385 g M →
    w100777 g M → w542819 g M

end w439130.w611278.w960567
