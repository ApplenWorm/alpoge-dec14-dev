import P.M83666
import P.M19748
import P.M87860

open w403962.v724242
namespace w595962.w325710

structure w200862 {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (w507421 f)) (φ : w507421 f →+* w687479) :
    Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut w687479, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (v251235 r x)
  extend : ∀ r ∈ Z, v251235 r (v485831 f) = r ∧ ∃ γ : RingAut w687479, ∀ x, γ (φ x) = φ (v251235 r x)

def w943029 (H : ℕ) (z : w687479) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

end w595962.w325710
