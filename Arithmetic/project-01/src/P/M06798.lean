import P.M98206
import P.M05632
import P.M58490
import P.M50399
import P.M06476
import P.M82723

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def w733006 (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : w529675 (Fin g) r) : ℂ := w385834 Ω (v382633 (w837989 b))

def w620957 (g r : ℕ) : Set (w529675 (Fin g) r → ℂ) := {y | ∃ (Ω : _) (c : ℂ), w421579 Ω ∧ c ≠ 0 ∧ y = c • w733006 r Ω}

structure w463224 (M : End ℂ (w529675 (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (w529675 (Fin g) r)) (ε : w529675 (Fin g) r → ℂ), (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (w837989 b' - w837989 b) ∈ w829584 _ → 4 • (w837989 (π b') - w837989 (π b)) ∈ w829584 _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ w620957 g r, M y ∈ w620957 g r

def w084172 (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  w421579 Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def w583508 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := w084172 (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def w363707 (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, w421579 Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = ex (t / r ^ 2) ^ N * φ (ex (t / r ^ 2))

abbrev v071449 (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def w942729 (u : v071449 g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def v990159 (r : ℕ) (u : v071449 g) : w529675 (Fin g) r → ℂ := Complex.exp u.1 • w733006 r (w942729 u)

end w357067.K.w196953

end
