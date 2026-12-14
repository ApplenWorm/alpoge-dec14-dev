import P.M00823

namespace w403962.w180618
open NumberField Module w439130 _root_.w351061

theorem w921537 (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* w845435.w340002) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : w845435.w650212 (MvPolynomial.map i G)) (hη : ∀ m, ht (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0) :
    max (ht x) (ht y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K) :=
  have both := w284285 _ δ K i G η rfl hδ hG hη ![x, y] h
  max_le (both 0) (both 1)

end w403962.w180618
