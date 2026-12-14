module
public import P.M44426

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w658551 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (β : F), β ≠ 0 →
    Real.exp (-((Module.finrank ℚ F : ℝ) * w819823 ![β])) ≤ ‖σ β‖

def w455368 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (x : Fin n → ℤ), x ≠ 0 →
    w819823 ![∑ i, α i * (x i : F)] ≤ w819823 α + Real.log (n * w646365 x)

def w630229 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (α : Fin (m + 1) → F) (y x : Fin (m + 1) → ℤ),
    y ≠ 0 → y ⬝ᵥ x = 0 → ∃ (α' : Fin m → F) (x' : Fin m → ℤ),
      ∑ i, α' i * (x' i : F) = ∑ i, α i * (x i : F) ∧ w646365 x' ≤ w646365 x ∧
        w819823 α' ≤ w819823 α + Real.log (2 * w646365 y)

def w455976 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin n → F :=
  Fin.cons α fun j => Pi.single j 1

def w893885 {n : ℕ} (i₀ : Fin n) : Fin n → Fin (n + 1) := fun i => if i = i₀ then 0 else i.succ

def w907679 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (i₀ : Fin n), α i₀ ≠ 0 →
    LinearIndependent F (fun i => w455976 α (w893885 i₀ i)) ∧ w682728 (w455976 α) = w802410 α ∧
      ∀ (σ : F →+* ℂ) (x : Fin n → ℤ),
        ∏ i : Fin n, ‖∑ j : Fin n, σ (w455976 α (w893885 i₀ i) j) * (x j : ℂ)‖ ≤
          ‖∑ j, σ (α j) * (x j : ℂ)‖ * w646365 x ^ (n - 1)

def w895455 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F), 0 ≤ w819823 α ∧ 1 + w819823 α ≤ w802410 α) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), x ≠ 0 → 1 ≤ w646365 x

def w524820 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, d, _ => d
  | m + 2, d, t =>
    max (d * (m + 3 + A (m + 2) (m + 3) d t)) (w524820 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t))

end w439130.v447140.v804606
