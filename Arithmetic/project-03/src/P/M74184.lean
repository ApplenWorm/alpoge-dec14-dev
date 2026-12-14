module
public import P.M53833

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open Dual IntermediateField
open scoped NNReal

namespace w157590

def w440297 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E]
  [Algebra w687479 Ω] (a : F →ₐ[w687479] Ω) (b : E →ₐ[w687479] Ω) (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  w919700 a b → v359387 w687479 T → v359387 w687479 T' → v359387 w687479 (Fin.append (a ∘ T) (b ∘ T'))

def w244342 : Prop := w324639 fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F)
  (T' : Fin g' → E), w167902 s (w578634 w b) T' → w549286 s.v w (Fin.append (a ∘ T) (b ∘ T')) →
    w204336 b w (a ∘ T)

end w157590
end w439130.w611278.w561494
