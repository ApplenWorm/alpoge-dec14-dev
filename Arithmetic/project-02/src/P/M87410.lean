module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w408040

open NumberField Height Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def v732650 (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r + 1) → L) :
    Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

structure v329938 (ρ : ι → MvPolynomial (Fin (r + 1)) F) where
  m : ℕ
  M : ℕ
  N : ℕ
  σ : Fin N → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F
  pos : 0 < m
  homogeneous : ∀ a b,
    (σ a b).IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (M, m)
  glue : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), v732650 ρ x y → ∀ a b c,
    x c ^ (M + m + 1) * aeval (Sum.elim x y) (σ a b) = x b ^ (M + m + 1) * aeval (Sum.elim x y) (σ a c)
  w049674 : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), v732650 ρ x y → ∀ a b (t : L),
    aeval (Sum.elim x (y + t • x)) (σ a b) = aeval (Sum.elim x y) (σ a b)

def v329938.w504273 {ρ : ι → MvPolynomial (Fin (r + 1)) F} (s : v329938 ρ)
    (g : MvPolynomial (Fin (r + 1)) F) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), v732650 ρ x y → aeval x g ≠ 0 →
    (∀ a b, aeval (Sum.elim x y) (s.σ a b) = 0) → ∃ t : L, y = t • x

def w078202 {K : Type} [CommRing K] {κ : Type} {n : ℕ} (z : κ → K) (y : Fin n → κ → K)
    (I : Fin (n + 1) → κ) : K :=
  (Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → K) j (I i)).det

def w499660 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ)
    (g : MvPolynomial (Fin (r + 1)) F) (e : ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → g.IsHomogeneous e →
    ∀ s : v329938 ρ, s.w504273 g →
      {P : Projectivization F (Fin (r + 1) → F) | (∀ i, eval P.rep (ρ i) = 0) ∧ eval P.rep g ≠ 0}.Finite

end w439130.w408040
