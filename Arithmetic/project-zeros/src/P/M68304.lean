module

public import P.M13559
public import P.M84403

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w617739 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 (w125063 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 F.w391006) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  have w512847 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.w751549.le (inv_nonneg.2 (pow_pos w512847 k).le)
  rw [w522291 E F]
  linarith

end w920300.w541013.w928397

end
