module
public import P.M59972
public import P.M90161

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field

theorem v602443.w451471 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {w809109 : ℝ} {m0 : ℕ}
    (hL : v602443 h w809109 m0) (τ : L ≃ₐ[ℚ] L) : w358406 (h.v072991 τ) w809109 := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.w242273
      cover := hL.cover τ
      w885205 := fun a j => (hL.house τ a).1 j
      w671160 := fun a => (hL.house τ a).2 }

end w883580.Field
