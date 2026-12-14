import P.M36938
import P.M00167

noncomputable section
namespace w439130.w611278.w960669.w077684
open MvPolynomial Complex
open scoped Nat

variable {g : ℕ}

def w059773 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  F (fun j => v j + M * k.1 j) (fun j => v' j + M * k.2 j) * w745677 τ 0 (fun j => v j + M * k.1 j) *
    w745677 τ 0 (fun j => v' j + M * k.2 j)

def w600798 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ) : ℂ :=
  ∑' k, w059773 M τ F v v' k

def w052169 (P : MvPolynomial (Fin g) ℂ) (u u' : Fin g → ℝ) : ℂ :=
  eval (fun j => (u j : ℂ) + I * u' j) P

def w784049 : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ), 0 < M →
  w137641 τ → (∀ c : w935068 g M × w935068 g M, v259780 τ c P = 0) → ∀ a a' : Fin g → Fin M,
    w600798 M τ (w052169 P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) = 0

def w892680 (d n : ℕ) : ℕ := (n + 1) ^ ((n + 1) * d)

def w713571 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (Q : MvPolynomial ι ℂ) (ε : ℝ),
  Q.totalDegree ≤ n → (∀ j : ι → Fin (n + 1), ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ ≤ ε) →
    ∀ x : ι → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ≤ ε * w892680 (Fintype.card ι) n * (1 + ∑ i, |x i|) ^ (Fintype.card ι * n)

def w060991 (g d : ℕ) : ℕ := 2 ^ (4 * (g + d + 4)) * (g + 1)!

def w204584 : Prop := ∀ (g d M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (B : ℝ)
  (v v' : Fin g → ℝ), w595962.v354052 τ → w060991 g d ≤ M → (∀ j, |v j| ≤ 1) → (∀ j, |v' j| ≤ 1) →
    (∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) →
      Summable (w059773 M τ F v v') ∧
        ‖∑' k, if k = 0 then 0 else w059773 M τ F v v' k‖ ≤ B * Real.exp (-M) * ‖w745677 τ 0 v * w745677 τ 0 v'‖

end w439130.w611278.w960669.w077684
