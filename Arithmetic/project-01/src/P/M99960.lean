module
public import P.M81242
import P.M14132
import P.M17076
import P.M25826
import P.M15226
import P.M34626
import P.M97265
import P.M93488
import P.M20786
import P.M74743
import P.M16168
import P.M14345

@[expose] public section

namespace w439130.V.w121505

theorem w972792 : w862270 := by
  intro w251088 w406222 F _ _ 𝒢 a X L
  have w354342 := w365581 w251088
  have w724196 := w413996 w406222
  refine ⟨fun X' L' f h₁ h₂ h₃ hf ↦ w056708 F 𝒢 X L X' L' f h₁ h₂ h₃ hf,
    fun hX ↦ w762814 F 𝒢 X L hX, w354342 F 𝒢,
    fun ι _ y P h₁ h₂ h₃ h₄ h₅ h₆ ↦ w724196 F 𝒢 a X L ι y P h₁ h₂ h₃ h₄ h₅ h₆, ?_,
    fun f v h₁ h₂ h₃ ↦ w432617 w056708 w762814 w354342 w724196 w115731
      w912248 w435100 w356370 F 𝒢 a X L f v h₁ h₂ h₃, ?_⟩
  · intro f hR hf
    have hX : 1 ≤ X := le_trans (by norm_num) hR.2.2.1
    have w713276 := w115731 F 𝒢 a X L f hR hf
    exact ⟨w713276, w912248 F 𝒢 X L f hX hf w713276⟩
  · intro L' J hD
    refine ⟨(w865325 F 𝒢 a X L L' J hD).1, fun a₁ L₁ L₁' h₁ h₂ h₃ ↦
      ⟨fun h₄ ↦ (w865325 F 𝒢 a X L L' J hD).2 a₁ L₁ L₁' h₁ h₂ h₃ h₄,
        fun k hk ↦ (w124986 F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).1 hk,
        fun k hk ↦ (w124986 F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).2 hk⟩⟩

end w439130.V.w121505
