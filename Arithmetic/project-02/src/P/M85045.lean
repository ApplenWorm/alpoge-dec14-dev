import P.M53459
import P.M17261
import P.M80622
import P.M19101

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w628928 : w742130 := by
  refine fun hL => ⟨fun g C hC => w110192 hL hC, fun A γ h => ⟨fun j hj => h.w153105 hj, ?_, ?_, ?_⟩⟩
  · rintro rfl
    exact h.w070944
  · intro A' hle δ hδ
    refine ⟨h.w679995 hle hδ, fun y _ => ?_⟩
    obtain ⟨y', hy', hp⟩ := (h.w679995 hle hδ).w013197 y
    exact ⟨y', hy', fun n hn => hp n (by push_cast at hn ⊢; omega)⟩
  · obtain ⟨B, hB⟩ := w725327 A
    obtain ⟨γ', hγ⟩ := hB.w751138 h
    exact ⟨B, γ', hB, hB.le, hγ, hB.v018296, hB.v210873⟩

end w439130.w705092.w742786
