import P.M24050

section

noncomputable section
namespace w439130.w443143
open NumberField IsDedekindDomain Module Polynomial w351061

section
variable {F : Type} [Field F] [NumberField F]

def w681076 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def w479038 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

end

def w772194 (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def w682111 (m d : ℕ) (C : ℝ) : Prop := ∀ N, w772194 N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * w479038 F + 200 * m ^ 2 * (w681076 f + 1) + C

def v810589 : Prop := ∀ m d, ∃ C, w682111 m d C

end w439130.w443143
