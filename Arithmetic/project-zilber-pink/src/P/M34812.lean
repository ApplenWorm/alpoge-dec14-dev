module
public import P.M25131
public import P.M86677
public import P.M49581

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961
namespace w046700
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w495020 {k : ℕ} (E : h.w555175 k) {x : L} (hp : E.w932892 (x, 1)) (j : ℕ) :
    E.w915440 (j + 1) ⊓ (⊥ : h.W.M.Sub Unit).v663963 (w904492.w781849 (x, (1 : L)) (j + 1)) =
      (E.w915440 j).map (w904492.w271316 (1 : L) (-x) j) := by
  have hp0 : ((x, (1 : L)) : L × L) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.snd h0)
  have w441061 := w904492.w599708 (M := h.W.M) hp0 j
  have w479898 : E.w932892 (-x, -(1 : L)) := by
    refine ⟨fun h0 => one_ne_zero (neg_eq_zero.mp (congrArg Prod.snd h0)), fun v => ?_⟩
    have := hp.2 v
    simp only [w904492.v999155.v957874, mul_neg, mul_one] at this ⊢
    rw [← neg_add]
    exact neg_ne_zero.mpr this
  have w900903 := E.tov999155.w933833 (α := (1 : L)) (β := -x) (by simpa using w479898) j
  rw [w441061, ← w900903]
  apply Subtype.ext
  change (E.w915440 (j + 1)).1 ⊓ Submodule.map _ ⊤ =
    Submodule.map _ (Submodule.comap _ (E.w915440 (j + 1)).1)
  rw [Submodule.map_comap_eq, Submodule.map_top, inf_comm]

end w046700
end w883580.Field
