import P.M00962
import P.M83567

namespace w595962.w325710

open w807688 w342339

structure w200862 {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (w507421 f)) (φ : w507421 f →+* w340002) : Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut w340002, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (v251235 r x)
  extend : ∀ r ∈ Z, v251235 r (v485831 f) = r ∧ ∃ γ : RingAut w340002, ∀ x, γ (φ x) = φ (v251235 r x)

def w943029 (H : ℕ) (z : w340002) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧ Polynomial.aeval z P = 0

end w595962.w325710
