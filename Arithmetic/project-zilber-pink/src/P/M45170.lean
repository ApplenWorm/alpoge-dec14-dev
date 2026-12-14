module
public import P.M85910

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w234940
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w523306 (I : Finset v642603) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ)
    (hS : v747052.v968609 (w127576 w142571.v818032 h.W.F I) κ S) :
    v747052.v968609 (w127576 w142571.v818032 h.A.F I) (κ × h.D) (h.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hxI, rfl⟩ := hU
    rw [h.w645920 x a hx, h.w196184]
    exact v747052.v968609.v361912 fun _ => v747052.v968609.gen ⟨x, a, hx, hxI, rfl⟩
  | bot ι => rw [map_bot]; exact v747052.v968609.bot _
  | inf _ _ w615803 w941401 => rw [map_inf]; exact v747052.v968609.inf w615803 w941401
  | sup _ _ w615803 w941401 => rw [map_sup]; exact v747052.v968609.sup w615803 w941401
  | map t _ ih => rw [h.e_map]; exact v747052.v968609.map _ ih
  | comap t _ ih => rw [h.w578560]; exact v747052.v968609.comap _ ih

end w883580.Field.w234940
