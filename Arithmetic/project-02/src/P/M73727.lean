import P.M18744
import P.M16617

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

def v220501 {R : Type} [CommRing R] (n : ℕ) (u : R) : R[X] := X ^ (n + 1) + (C ((n : R) ^ n) + C u * X) ^ n

def w442389 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F), 0 < n → (v220501 n u).Monic ∧
  (v220501 n u).natDegree = n + 1 ∧ (v220501 n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 ∧
  (u ^ (n + 1) ≠ (n + 1) ^ (n + 1) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (α : Fin (n + 1) → E), Function.Injective α ∧ v220501 n (algebraMap F E u) = ∏ i, (X - C (α i)))

def w978638 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (w : FinitePlace E), w u ≤ 1 → v220501 n u = ∏ i, (X - C (α i)) → w K ≤ v225305 w.1 α

def w475116 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ B ≥ (1 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (t : ℝ), IsIntegral ℤ u → v220501 n u = ∏ i, (X - C (α i)) → B ≤ t →
    (∀ v : InfinitePlace E, t ≤ v u) → finrank ℚ E * (n * Real.log t - B) ≤ w266979 α

def w799464 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F) (m : ℕ), 0 < n → 0 < m →
  IsIntegral ℤ u → (∀ w : FinitePlace F, w m = 1 → w (n * (u ^ (n + 1) - (n + 1) ^ (n + 1))) = 1) →
    {w | ¬ w966096 (v220501 n u) w}.Finite ∧ w563039 {w | ¬ w966096 (v220501 n u) w} ≤ finrank ℚ F * Real.log m

def w288939 : Prop := ∀ d m : ℕ, 0 < d → 0 < m → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : F), u ^ d = m ∧
  finrank ℚ F ≤ d ∧ Real.log |(NumberField.discr F : ℝ)| ≤ finrank ℚ F * ((d - 1) * (Real.log 2 + Real.log m / d))

def v280951 (e : ℕ) (t : ℂ) : ℂ[X] :=
  X * (X ^ 2 - 1) ^ e - C (t / 2) * (X + 1) ^ (2 * e) - C (1 / (2 * t)) * (X - 1) ^ (2 * e)

def w520994 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ t : ℝ, B ≤ t → ∃ w : Fin (2 * e + 1) → ℂ,
  v280951 e t = ∏ i, (X - C (w i)) ∧ t ≤ B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ∧
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ≤ B * t

def w430560 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ (t : ℝ) (w : Fin (2 * e + 1) → ℂ), B ≤ t →
  v280951 e t = ∏ i, (X - C (w i)) → (∀ i, w i ≠ 0) ∧ ∃ i j, t ≤ B * ‖w i‖ ∧ 2 * ‖w j‖ ≤ ‖w i‖

def w701720 : Prop := ∀ e : ℕ, ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ size f ≤ B * t ∧
  (f.map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X) = C ((√2 : ℂ) ^ (2 * e + 1)) * v280951 e t

def w296351 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ f.Monic ∧
  f.natDegree = 2 * e + 1 ∧ f.coeff 0 ≠ 0 ∧ size f ≤ B * t ∧ t ≤ B * |(f.discr : ℝ)| ∧ |(f.discr : ℝ)| ≤ B * t ∧
    ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, t ≤ B * ‖α‖ ∧ 2 * ‖β‖ ≤ ‖α‖

def w860615 : Prop := w056826 → w442389

def w169668 : Prop := w056826 → w442389 → w978638

def w042115 : Prop := w978638 → w475116

def w645979 : Prop := w920195 → w442389 → w799464

def w733607 : Prop := w442389 → w475116 → w799464 → w608852

def w329707 : Prop := w442389 → w475116 → w799464 → w288939 → w297339

def w768033 : Prop := w056826 → w520994 → w430560 → w701720 → w296351

def w596245 : Prop := w296351 → w456818

def w686006 : Prop := w056826 → w296351 → w870072

structure w836271 : Prop where
  w759667 : w288939
  w104277 : w520994
  w861105 : w430560
  w519131 : w701720
  w266245 : w860615
  w896274 : w169668
  w188139 : w042115
  w788744 : w645979
  w119804 : w733607
  w397564 : w329707
  w958594 : w768033
  w007856 : w596245
  w571632 : w686006

theorem w836271.top (s : w836271) (h₁ : w056826) (h₂ : w920195) :
    w608852 ∧ w297339 ∧ w456818 ∧ w870072 := by
  have w266245 := s.w266245 h₁
  have w896274 := s.w896274 h₁ w266245
  have w188139 := s.w188139 w896274
  have w788744 := s.w788744 h₂ w266245
  have w119804 := s.w119804 w266245 w188139 w788744
  have w397564 := s.w397564 w266245 w188139 w788744 s.w759667
  have w958594 := s.w958594 h₁ s.w104277 s.w861105 s.w519131
  have w007856 := s.w007856 w958594
  have w571632 := s.w571632 h₁ w958594
  exact ⟨w119804, w397564, w007856, w571632⟩

end w439130.w705092.w564828
