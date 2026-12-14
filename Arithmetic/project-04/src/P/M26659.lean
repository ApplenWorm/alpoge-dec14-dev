import Mathlib
set_option autoImplicit false

namespace w901613
open MvPolynomial

structure w201436 (K : Type) [Field K] (δ : ℕ) where
  F : Fin 3 → MvPolynomial (Fin 3) K
  hom : ∀ i, (F i).IsHomogeneous δ
  w458269 : ∀ x : Fin 3 → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {δ : ℕ}
noncomputable def w201436.v089970 (f : w201436 K δ) (x : Fin 3 → K) : Fin 3 → K := fun i => eval x (f.F i)
def w201436.v930451 (f : w201436 K δ) (x : Fin 3 → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.v089970^[n] x = c • f.v089970^[m] x
def w201436.w949109 (f : w201436 K δ) (x : Fin 3 → K) : Prop := ∃ (n : ℕ) (c : K), 0 < n ∧ f.v089970^[n] x = c • x

def w721538 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K δ),
  ∃ (G : MvPolynomial (Fin 3) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.v930451 x → eval x G = 0
def v595275 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.w949109 P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ
def w759970 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.v930451 P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ

end w901613
