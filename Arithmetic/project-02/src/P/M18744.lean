import P.M84763

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092

def w608852 : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ℚ[X])
  (α : Fin d → E), Function.Injective α ∧ f.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) ∧ {w | ¬ w966096 f w}.Finite ∧
    M ≤ w266979 α / finrank ℚ E ∧ w563039 {w | ¬ w966096 f w} ≤ w266979 α / finrank ℚ E + B

def w297339 : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (F E : Type) (_ : Field F) (_ : NumberField F)
  (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (f : F[X]) (α : Fin d → E), finrank ℚ F ≤ d ∧
    Function.Injective α ∧ f.map (algebraMap F E) = ∏ i, (X - C (α i)) ∧ {w | ¬ w966096 f w}.Finite ∧
    M ≤ w266979 α / finrank F E ∧ w563039 {w | ¬ w966096 f w} ≤ B ∧
    Real.log |(NumberField.discr F : ℝ)| ≤ w266979 α / finrank F E + B

def w456818 : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧
  M ≤ |(f.discr : ℝ)| ∧ ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, |(f.discr : ℝ)| ≤ B * ‖α - β‖

def w870072 : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.natDegree = d ∧ M ≤ |(f.discr : ℝ)| ∧
  ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ∃ q : ℚ, aeval q f ≠ 0 ∧ ‖α - q‖ ≤ ‖α - β‖ ∧
    size f * q.den ≤ B * |(f.discr : ℝ)| ∧ ‖α - q‖ * (|(f.discr : ℝ)| * (q.den : ℝ) ^ 2) ≤ B

end w439130.w705092
