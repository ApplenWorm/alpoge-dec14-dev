module
public import P.M39924
public import P.M49128
public import P.M17365

@[expose] public section

namespace w387988.v622112


open Polynomial
open scoped NNReal

theorem w410379 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (hQ : Q.Monic) (x₀ a x₁ : K) (w e M : ℕ) (hw : 0 < w)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) (ha : v (a - x₀) ≤ r) (hx : v (x₁ - x₀) ≤ r)
    (hint : ∀ i m, v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m) ≤ 1)
    (w800715 : ∀ i m, (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m ≠ 0 → (Q.natDegree - i) * M ≤ w * m 0 + w * m 1)
    (w157548 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (w376912 (RingHom.id K) Q a).coeff i)
    (y : K) (hy : (w147784 (w376912 (RingHom.id K) Q a) x₁ e).IsRoot y) :
    v y ≤ r ^ ((M : ℝ) / w - e) := by
  have hS : (w376912 (RingHom.id K) Q a).Monic := hQ.map _
  have w795580 : (w376912 (RingHom.id K) Q a).natDegree = Q.natDegree := hQ.natDegree_map _
  refine w494706 v _ hS x₀ x₁ e ((M : ℝ) / w) r hr hr1 hx
    (fun i => w795580 ▸ w157548 i) (fun i m => ?_) y hy
  have h := w709937 v (Q.coeff i) x₀ a w ((Q.natDegree - i) * M) hw r hr1
    (hint i) (w800715 i) ha m
  have w354342 : (((Q.natDegree - i) * M : ℕ) : ℝ) / w = ((Q.natDegree - i : ℕ) : ℝ) * ((M : ℝ) / w) := by
    push_cast; ring
  rw [w795580, ← w354342]
  simpa only [w376912, coeff_map] using h

end w387988.v622112
