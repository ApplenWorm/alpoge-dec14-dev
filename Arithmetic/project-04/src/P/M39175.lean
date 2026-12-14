module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

def w439020 (L' : Type) {K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (f : Fin (g + 1) → K') : ⋀[K']^g Ω[K'⁄L'] :=
  ∑ k : Fin (g + 1), ((-1 : K') ^ (k : ℕ) * f k) •
    exteriorPower.ιMulti K' g (fun j : Fin g => KaehlerDifferential.D L' K' (f (k.succAbove j)))

def w127550 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → w935068 g M) (b : w935068 g M) : ℂ :=
  w938599 M τ z I / ((2 * Real.pi * Complex.I) ^ g * w667951 M τ b ^ 2)

def w270325 (g M : ℕ) : w935068 g M ⊕ w935068 g M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def w220811 (g M N₁ : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → w935068 g M) (b : w935068 g M),
    ∃ (n : ℕ) (d : Fin n → MvPolynomial (w935068 g M ⊕ w935068 g M) ℤ),
      (∀ j, (d j).IsWeightedHomogeneous (w270325 g M) ((j + 1) * (g + 1))) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w667951 M τ b ≠ 0 → ∀ z : Fin g → ℂ,
        (N₁ * w127550 M τ z I b) ^ n +
          ∑ j : Fin n, aeval (Sum.elim (fun c => w667951 M τ c / w667951 M τ b)
            (fun c => w304546 M τ z c)) (d j) *
            (N₁ * w127550 M τ z I b) ^ (n - 1 - (j : ℕ)) = 0

def w659225 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    w220811 g M N₁

def w512048 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (f : Fin (g + 1) → K'),
    f 0 ≠ 0 →
      f 0 ^ (g + 1) • exteriorPower.ιMulti K' g
          (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
        w439020 L' f

def w946212 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (ι : Type) [Fintype ι]
    (a : Fin (g + 1) → ι → L') (r : ι → K'),
    w439020 L' (fun j => ∑ c, algebraMap L' K' (a j c) * r c) =
      ∑ e : Fin (g + 1) → ι, (∏ j, algebraMap L' K' (a j (e j))) •
        w439020 L' (fun j => r (e j))

def w616132 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : w219925 L K g) (ω : ⋀[K]^g Ω[K⁄L]), ∃ e : K, ω = e • m.w876779 L K

def w243226 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : w219925 L K g) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (f : Fin (g + 1) → K) (e : K),
    w439020 L f = e • m.w876779 L K →
      w439020 L' (fun j => algebraMap K K' (f j)) = algebraMap K K' e • m.w876779 L' K'

def w858099 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), w137641 τ → w099430 L i τ M F ρ →
    ∀ k : w508860 hM ρ,
      (∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (k : F) z = 0) → k = 0

def w169920 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), w137641 τ → w099430 L i τ M F ρ →
    (∀ c, ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (w944897 hM ρ c : F) z =
      w304546 M τ z c / w304546 M τ z (w450659 hM)) ∧
    ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι L) (k : ι → w508860 hM ρ),
      ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ ((aeval k P : w508860 hM ρ) : F)
        z = eval₂ i (fun j => w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (k j : F) z) P

def w432419 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L) (κ : ℂ),
      w667951 M τ = κ • (i ∘ y) → κ ≠ 0 →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m₀ : w219925 L (w508860 hM ρ) g,
          (∀ᵐ z, w248793 hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ∀ (b : w935068 g M) (e : Fin (g + 1) → w935068 g M)
            (V : w508860 hM ρ), y b ≠ 0 →
            w439020 L (fun j => w944897 hM ρ (e j)) =
              V • (algebraMap L (w508860 hM ρ) (y b ^ 2) • m₀.w876779 L _) →
            ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (V : F) z =
              w127550 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b /
                w304546 M τ z (w450659 hM) ^ (g + 1)

def w406968 : Prop :=
  w512048 → w946212 → w616132 → w243226 →
    w858099 → w169920 → w432419 → w446931 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), 4 ∣ M → w220811 g M N₁ →
      w100302 g M hM N₁


def w610492 (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → w935068 g M,
    ∃ q : Polynomial (MvPolynomial (w935068 g M ⊕ w935068 g M) ℚ), q.Monic ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), w137641 τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * w667951 M τ c)
            (fun c => (t : ℂ) * w304546 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (w938599 M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def w903543 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w610492 g M) →
    w659225

end w439130.w611278
