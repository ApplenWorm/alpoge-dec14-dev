module

public import P.M15433
public import P.M18855

@[expose] public section

namespace w883580

open NumberField

theorem w085564
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      w238839 (w761053 L) (w844987 L) δ) :
    w697485 := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := w723916 K
  have hK' := w645951 L K' (h L)
  unfold w937773 at hK' ⊢
  rwa [w188393 e]

end w883580
