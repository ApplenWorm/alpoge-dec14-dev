import P.M97649
import P.M10993

noncomputable section
namespace w439130.w180618
open NumberField Polynomial D

def v406768 : Prop := ∀ a N d : ℕ,
  v849713.w371349 a N d ((15 * a * N * d : ℝ) ^ (16 * 10 ^ 7 * d)) ((15 * a * N * d : ℝ) ^ (31 * 10 ^ 14 * d))

def w443143 : Prop := ∀ N m d : ℕ, w732003 N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      w351061.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + v074802 f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)

def w906751 : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, v374654 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      w351061.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + v088786 G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)

def w209440 : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w845435.w340002)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    w845435.w650212 (MvPolynomial.map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      w351061.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end w439130.w180618
