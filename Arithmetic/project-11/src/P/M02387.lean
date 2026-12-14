import P.M40876

noncomputable section
namespace w403962.w180618
open w439130 w439130.D
open NumberField Polynomial

def w652405 (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam ∧
        v152075 G + w351061.ht α + w351061.ht β + v088786 lam ≤ cS N m * (1 + v074802 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def w479620 (w335936 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F, v374654 N G →
    ∃ (G' : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 1 N G' α β lam ∧
      v152075 G' + w351061.ht α + w351061.ht β + v088786 lam ≤ w335936 N * (1 + v088786 G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        w351061.ht (P j / P i) ≤ w335936 N * (1 + v088786 G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ w351061.ht (P j / P i) ≤
            w335936 N * (1 + v088786 G + w351061.ht t)

end w403962.w180618
