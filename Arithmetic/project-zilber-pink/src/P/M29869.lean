module
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341
open w357961 w903466 v767560

theorem w111440 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k) {q : K × K}
    (hq : q ≠ 0) (j : ℕ) :
    (D.v565840.v892529 q).step ((D.w492462 : ℝ) - j) = (D.w977455 (j + 1) (j + 1)).map (w904492.w781849 q (j + 1)) := by
  have hidx : D.v498322 ((D.w492462 : ℝ) - j) = j + 1 := by
    unfold w904492.v999155.v498322
    have hc : ⌈((D.w492462 : ℝ) - (j : ℝ))⌉ = (D.w492462 : ℤ) - j := by
      rw [show ((D.w492462 : ℝ) - (j : ℝ)) = (((D.w492462 : ℤ) - j : ℤ) : ℝ) by push_cast; ring]
      exact Int.ceil_intCast _
    rw [hc]
    omega
  change (D.w629235 (D.v498322 ((D.w492462 : ℝ) - j))).v892529 q = _
  rw [D.w515711 _ hq, hidx]

end w883580.Field.w696189.w098341
