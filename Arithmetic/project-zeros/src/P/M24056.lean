module

public import P.M87576
public import P.M81186
public import P.M78632
public import P.M85606

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w896954 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * w225675 F.w660904 ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.w660904 (E.w306712 (w244122 F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w587482.w106310 (L := L)
  obtain ⟨c₂, h₂⟩ := w587482.w529125 hH κ k
  refine ⟨max c₁ c₂, fun E hE F hM => ?_⟩
  have hm := h₁ E (hE.mono (le_max_left _ _)) F
  have hi := h₂ E (hE.mono (le_max_right _ _)) F hM
  have key := (E.S.v485645.w429547 F.w660904 (E.A • w244122 F)).1
  rw [w346616.w732033.w289769.w092284 E.w.toExt hm, w659468] at key
  exact hi.trans key

end w920300.w541013.w415458

end
