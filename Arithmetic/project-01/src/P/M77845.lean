import P.M65233

namespace w595962

open Matrix NumberField w807688

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def w841060 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => w382696 Ω).submatrix finProdFinEquiv.symm id

def w232148 (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := w242173.K.w421579 W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ v610481 W ↔ ∃ m : κ → ℤ, N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

def w853788 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ n M, M ≠ 0 → 8 ∣ M → w668437 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, w957564 Λ Ω ∧ ∀ W, w232148 (w841060 Ω) W →
    ∃ (L : w870640) (_ : NumberField L) (z : w644027 (8 * g * 4) M L), z.Ω = W ∧ Module.finrank ℚ L ≤ D (n + M) ∧
      Real.log |(discr L : ℝ)| ≤ D (n + M)

end w595962
