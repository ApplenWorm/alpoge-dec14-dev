import P.M40876

noncomputable section
namespace w439130.v849713
open NumberField Polynomial D

def w371349 (a N d : ℕ) (A B : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        w351061.ht t ≤ A * (1 + v152075 G + w351061.ht α + w351061.ht β + v088786 lam + Real.log |(discr F : ℝ)|) + B

def w567413 : Prop := ∀ a N d : ℕ,
  w371349 a N d ((15 * a * N * d : ℝ) ^ (10 ^ 13 * d ^ 3)) ((15 * a * N * d : ℝ) ^ (10 ^ 38 * d ^ 3))

def w096847 : Prop := ∀ N m d : ℕ, w732003 N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      w351061.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + v074802 f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (10 ^ 38 * d ^ 3)

def w299014 : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, v374654 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      w351061.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + v088786 G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (2 * 10 ^ 38 * d ^ 3)

end w439130.v849713
