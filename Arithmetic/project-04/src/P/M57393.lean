import P.M00897
import P.M33238

set_option autoImplicit false
noncomputable section
namespace w258468.w496427.V
open w803620
open w848704 (w687479)
theorem w589363 (w676138 : w803620.w846000) (sub : w803620.w456900) (down : w803620.w825979) (w401430 : w803620.w357598) (pow : w803620.w896348) (cmp : w803620.w720146) (w670872 : w803620.w994896) : w258468.V.w205635 := by
  intro w269440 w357368 w162415 en k Ω R _ _ _ _ _ _ _ _ s q d t y θ P x _ w281695 g tb ty top p0 e le n hn
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  have := w684624 k (AlgebraicClosure k)
  have c1 : Fintype.card (Fin q ⊕ Fin d) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have c2 : s ≤ (s + 1) ^ (s + 1) := (Nat.le_succ s).trans (Nat.le_self_pow (Nat.succ_ne_zero s) _)
  refine v044035 (q := w687479) (s := s) sub down w401430 pow cmp w670872 (IsAlgClosed.lift (R := ℚ) (S := w687479) (M := AlgebraicClosure k)).toRingHom (le_add_self.trans le) ((ack_pos _ _).trans_le hn)
    (fun k₀ _ _ P₀ f tr l Ω₀ R₀ _ _ _ _ _ _ t₀ y₀ w930615 d₀ w725080 g₀ => ?_) Ω R t y θ ⟨tb.1, ty.1, top, p0, e⟩ w281695 g
  have := w684624 w687479 k₀
  have := w684624 k₀ Ω₀
  obtain ⟨w747348, w583709, w462446, w810668⟩ := d₀.v042171
  obtain ⟨D, w900527, -⟩ := (w676138 Ω₀ R₀ w810668 _ y₀ w583709).1
  obtain ⟨w617143, w020316, w209388, w574720⟩ := w410564 d₀.w465623 d₀.top d₀.ne d₀.ev (l.trans c2)
  obtain ⟨m, m0, u, h⟩ := en k₀ ((s + 1) ^ (s + 1)) (w162415 (w357368 w269440) k₀ _ f (tr.trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos s)
    (Fintype.card_option.trans_le (Nat.succ_le_succ c1)))))) Ω₀ R₀ _ _ t₀ y₀ D w462446 w747348 w900527 w725080 g₀ ⟨c1.trans c2, w617143, w020316, w930615, w209388, w574720⟩
  exact ⟨m, m0, (v952775 rfl u).trans hn, h⟩
end w258468.w496427.V
