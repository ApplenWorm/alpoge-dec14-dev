import P.M76958
import P.M38006

set_option autoImplicit false
namespace w399838.U
open w581521

theorem w857491 : w101355 := fun D j => by
  obtain ⟨E, e, h⟩ := w542701.w857491 D j
  refine ⟨E, e, h, fun R ⟨b, s, a⟩ l => ?_⟩
  have r : R ≤ R * R := Nat.le_mul_self R
  have r' : (R : ℤ) ≤ (R * R : ℕ) := Nat.cast_le.2 r
  refine ⟨le_trans b r, ⟨?_, fun k l m => ?_⟩, fun k => ?_⟩
  · have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this.ge.trans (Nat.mul_le_mul l s.1)
  · rcases h.c e k l m with o | ⟨a, b, d, o⟩ <;> rw [o]
    exacts [Nat.cast_nonneg _, (s.2 a b d).trans r']
  · obtain ⟨P, p, q, t, u⟩ := a ((e.symm k.1).2, ())
    exact ⟨P, p, q.trans r, fun i => (t i).trans r', by rw [h.2.2]; exact u⟩
theorem w938053 (ch : N.w722121) (cn : w964983.w731612) (lv : F.w249175) (base : w006228) (w095070 : w288750) (dq : w810138.w527224.w721935) : w280213 :=
  fun _ _ _ _ C h => w542701.w938053 ch cn lv dvd_rfl base w095070 dq three_pos C h

end w399838.U
