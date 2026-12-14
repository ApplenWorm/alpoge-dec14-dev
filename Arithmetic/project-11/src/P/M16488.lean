import P.M05258

section

noncomputable section
namespace w403962.w820376.v625783
open Polynomial NumberField w820376.w552837

def w860468 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
    (w' : AbsoluteValue L ℝ), IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def w682096 : Prop :=
  w874400 → w735179 → w704203 → w202056 → w860468 → w780319

theorem w276496 (hE : w860468) (hB : w682096) : w303314 :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end w403962.w820376.v625783
