module
public import P.M18976

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989

variable {T : ℕ → ℕ → ℕ}

theorem w531357 (hT : w710278 T) (h : w321634) :
    w037442 (w218176 T) :=
  h T hT

theorem w860562 (hT : w710278 T) (h₁ : w321634)
    (h₂ : w058448) (h₃ : w374962) :
    w902561 (w898079 T) :=
  h₃ h₂ _ (h₁ T hT)

theorem w780359 (hT : w710278 T) (h₁ : w321634)
    (h₂ : w058448) (h₃ : w374962) (h₄ : w760194)
    (h₅ : w750327) (h₆ : w569118) :
    w305345 (w566258 T) :=
  h₆ h₄ h₅ _ (w860562 hT h₁ h₂ h₃)

theorem w300609 (hT : w710278 T) (h₁ : w321634) (h₂ : w009739)
    (h₃ : w136095) (h₄ : w144147) : w736104 (w599756 T) :=
  h₄ h₂ h₃ _ (h₁ T hT)

end w439130.w409989.w451509
