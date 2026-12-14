module
public import P.M66040
public import Q.M32042
public import P.M58801

@[expose] public section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

def w694062 {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def w343242 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, w548559.v052606 B' m (l * T) ((l + c) * T) T P

def w647950 (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ w922033 p K m θ r l T s

def w311432 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : v129527 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ w548977 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ w199037 p dep K h ∈ w652669 p (2 * S) Q

def w030278 (q : ℕ) : ℕ := q + 4

def w521774 (q : ℕ) : ℕ := 3 * q + 16

def w606390 (q : ℕ) : ℕ := w030278 q + 1 + 2 * w521774 q

def w697493 (q : ℕ) : ℕ := w606390 q + 3

def w671148 (q l : ℕ) : ℕ := 4 ^ ((l + w030278 q + 1) / 2) - 1

def w634447 (q l : ℕ) : ℕ :=
  (fun N : ℕ => (N + 1) * N)^[2 * w671148 q l] (2 * (8 * (w671148 q l + 1) ^ 2 * (l + (w606390 q + 2))))

end w439130.w000119.v692232
