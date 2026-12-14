import P.M94074
import P.M16617

noncomputable section

open NumberField Height Module Polynomial

namespace w439130.w705092.w897473
open v746865

def w859600 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (α : Fin d → E), 3 ≤ d → Function.Injective α →
  (∀ v, 1 ≤ w503341 α v) ∧ {v | w503341 α v ≠ 1}.Finite ∧ (d - 2 : ℝ) * w161648 α ≤ d * w266979 α

def w282307 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (f : F[X]), f.Monic → m ∣ f.natDegree →
  f.discr ≠ 0 → {w | ¬ w354212 m f w}.Finite ∧ ∀ w, w354212 m f w → ∃ (a b t : F) (g : F[X]), a ≠ 0 ∧ t ≠ 0 ∧
    g = C (t ^ m / a ^ f.natDegree) * f.comp (C a * X + C b) ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

def w188368 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (g : E[X]) (β : Fin d → E)
  (v : FinitePlace E), 3 ≤ d → g ≠ 0 → w905247 g β → (∀ i, v (g.coeff i) ≤ 1) → v g.discr = 1 →
    w503341 β v = (v g.leadingCoeff)⁻¹

def w711672 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (S : Set (FinitePlace F)) (u : FinitePlace E → ℝ), S.Finite → (∀ v, 0 ≤ u v) → (Function.support u).Finite →
  (∀ w ∈ S, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧ ∀ v ∈ v834982 E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) →
    finrank F E * w563039 S ≤ ∑ᶠ v, u v

def w259223 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d m : ℕ)
  (f : F[X]) (α : Fin d → E), 3 ≤ d → m ∣ d → Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
    w563039 {w | ¬ w966096 f w} ≤ w563039 {w | ¬ w354212 m f w} + w161648 α / m / finrank F E

def w105111 : Prop := w056826 → w282307

def w964242 : Prop := w056826 → w188368

def w728411 : Prop := w056826 → w920195 → w728011 → w859600 → w282307 →
    w188368 → w711672 → w259223

def w801446 : Prop := w920195 → w859600 → w259223 → v501818 → w506683

def w040963 : Prop := w794947 → w180322

structure w836271 : Prop where
  w416809 : w859600
  w109836 : w711672
  w563847 : w105111
  w305429 : w964242
  w748303 : w728411
  w107844 : w801446
  w692235 : w040963

theorem w836271.top (s : w836271) (h₁ : w056826) (h₂ : w920195) (h₃ : w728011) (h₄ : v501818) (h₅ : w794947) :
    w506683 ∧ w180322 := by
  have w563847 := s.w563847 h₁
  have w305429 := s.w305429 h₁
  have w748303 := s.w748303 h₁ h₂ h₃ s.w416809 w563847 w305429 s.w109836
  have w107844 := s.w107844 h₂ s.w416809 w748303 h₄
  have w692235 := s.w692235 h₅
  exact ⟨w107844, w692235⟩

end w439130.w705092.w897473
