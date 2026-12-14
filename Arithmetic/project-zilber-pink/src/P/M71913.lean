import Mathlib

namespace w242173.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def w421579 (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def w040329 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def w443008 (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ w040329 a.1 + w040329 a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def w502884 (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = w502884 l

def w750543 (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (w040329 a.1 ⬝ᵥ w443008 Ω a)) * f (w443008 Ω a)

noncomputable def v159054 (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def v384309 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def w385834 (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (w040329 a.1 ⬝ᵥ w443008 Ω a) * v384309 Ω (w443008 Ω a)

abbrev w529675 (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def v749107 {m : ℕ} (b : w529675 n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def v821038 (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : w529675 n m) : ℂ :=
  v159054 1 (v749107 b) (w385834 Ω) ((m : ℝ) • a)

noncomputable def w619250 (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : w529675 n m) : ℂ :=
  ex (w040329 (v749107 b).1 ⬝ᵥ (w443008 Ω (v749107 b) + (2 * m : ℂ) • z)) * v384309 Ω ((m : ℂ) • z + w443008 Ω (v749107 b))

def w568167 (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end w242173.K
