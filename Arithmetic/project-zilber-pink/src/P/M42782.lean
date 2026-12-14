import P.M78877

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w397618.w534253 Matrix MvPolynomial

structure w237649 {T : w534253} (m : T.w558391) (R : ℕ) {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (x : Fin r → T.R) : Prop where
  sz : ∀ b i, |π b i| ≤ R
  eq : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  ind : AlgebraicIndependent w340002 x
  int : ∀ i, IsIntegral (Algebra.adjoin w340002 (Set.range x)) (m.z i)
variable (F : ℕ → ℕ)
def w087819 : Prop := w133799 fun T m R => ∀ r (π : Matrix (Fin r) m.κ ℤ) x, r ≤ R → w237649 m R π x → ∀ f ξ, v893965 ξ → w816339 ℂ R (w594299 m ξ) (T.ev ξ f) →
  ∃ Q : Polynomial (MvPolynomial (Fin r) w340002), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ F R ∧ (∀ i, v071449 (F R) (Q.coeff i)) ∧
    Q.eval₂ (aeval x : _ →ₐ[w340002] T.R) f = 0
def w140729 : Prop := w133799 fun T m R => ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _) (s : m.κ → ℤ), w237649 m (F R) π x ∧ ∀ i, |s i| ≤ F R ∧
  let A := Algebra.adjoin w340002 (Set.range x)
  Polynomial.aeval (∑ i, s i • m.z i) (minpoly A (∑ i, s i • m.z i)).derivative * m.z i ∈ Algebra.adjoin A {∑ i, s i • m.z i}

end w399838.M
