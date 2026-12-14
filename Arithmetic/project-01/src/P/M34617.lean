import P.M17225

namespace v790910

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain w217432
variable {K F : w870640}

structure w289150 (X : w589644 K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ w300491 X σ, w236420 t u

def w822407 : Prop := ∀ (K : w870640) (X : w589644 K), Nonempty (w289150 X)

def w971377 : Prop :=
  ∀ (K : w870640) (X : w589644 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ w300491 X σ), w236420 t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def w045149 : Prop :=
  ∀ (K : w870640) (X : w589644 K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := w300491 X i) n).ker = n ^ (2 * dim X)

end v790910
