import P.M38740
set_option autoImplicit false

namespace w740347
open MvPolynomial

def v721114 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.v599583 x.rep ≤ 1}.encard ≤ B
def w551207 : Prop := ∀ N δ d, 2 ≤ δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, x ≠ 0 → ¬ f.v930451 x → ε ≤ f.v599583 x
noncomputable def size {K : Type} [Field K] [NumberField K] {N δ : ℕ} (g : w985791.w201436 K N δ) : ℝ :=
  Height.logHeight fun p : Fin (N + 1) × (Fin (N + 1) → Fin (δ + 1)) => (g.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
def w805659 : Prop := ∀ N δ d, 1 ≤ N → 2 ≤ δ → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.v089970^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : w985791.w201436 K N δ), (∀ y, g.v089970 (u.1.mulVec y) = u.1.mulVec (f.v089970 y)) ∧ c * (1 + size g) ≤ f.v599583 x

end w740347
