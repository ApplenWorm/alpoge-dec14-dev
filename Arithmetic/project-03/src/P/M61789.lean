import P.M40876
import P.M10993

noncomputable section
namespace w439130.w577750
open NumberField Polynomial D

def v406768 : Prop := ∀ a N d : ℕ, w745676 a N d ((15 * a * N * d : ℝ) ^ (7 * 10 ^ 15 * d))

def w443143 : Prop := ∀ N m d : ℕ, w732003 N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      w351061.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (10 ^ 16 * d) * (1 + v074802 f + Real.log |(discr F : ℝ)|)

def w906751 : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, v374654 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      w351061.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (10 ^ 16 * d) * (1 + v088786 G + Real.log |(discr F : ℝ)|)

def w209440 : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w845435.w340002)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    w845435.w650212 (MvPolynomial.map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      w351061.ht (P j) ≤ (15 * δ * d : ℝ) ^ (10 ^ 17 * d) * (1 + H + Real.log |(discr K : ℝ)|)

end w439130.w577750
