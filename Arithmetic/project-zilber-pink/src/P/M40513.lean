module
public import P.M93282

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w745677 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) : ℂ :=
  exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def w223043 (s : Multiset (Fin g)) (u : Fin g → ℝ) : ℂ :=
  (s.map fun j => (u j : ℂ)).prod

def w909634 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, w223043 s (fun j => n j + a j) * w745677 τ z fun j => n j + a j

def w844450 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' k : Fin g → ℤ, w223043 s (fun j => u j + M * k j) * w745677 τ z fun j => u j + M * k j

def w970752 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : w935068 g M) : ℂ :=
  w909634 s τ (fun j => ((c.1 j : ℕ) : ℝ) / M) fun j => z j + ((c.2 j : ℕ) : ℂ) / M

def w090844 (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ := ∑ j, (τ j j).im

def w149763 (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  w137641 τ ∧ (∀ x : Fin g → ℝ, c * ∑ j, (τ j j).im * x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) ∧
    (∀ j, c ≤ (τ j j).im) ∧ ∀ i j, c * |(τ i j).im| ≤ (τ i i).im

def w804087 {M : ℕ} (c : w935068 g M) (s : w935068 g 2) : Prop :=
  ∀ j, (c.1 j : ℕ) % (M / 2) = s.1 j * (M / 4) ∧ (c.2 j : ℕ) % (M / 2) = s.2 j * (M / 4)

def w778806 {M : ℕ} (σ : w935068 g 2 → w935068 g M) : Prop :=
  ∀ s, w804087 (σ s) s

def w941579 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g 2 → w935068 g M) : ℂ :=
  ∏ s, w667951 M τ (σ s)

end w439130.w611278
