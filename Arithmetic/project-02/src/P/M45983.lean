import P.M86467
import P.M90424
import P.M51621

namespace w439130.w705092.Cone
open w439130.V w439130.V.w618655 w374723

theorem w902838 (g : ℕ) : w121505.w642877 g ≤ (ack 4)^[5] g := by
  refine (w956406 5 _).trans ?_
  have w803773 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, 4 * 2 ^ x ≤ f x) → f (5 + 10 ^ 8 * (g + 1) ^ 3) ≤ f^[5] g := by
    intro f hf h
    have lt : ∀ x, 4 * (x + 1) ≤ f x := fun x => (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self).trans (h x)
    refine hf (show _ ≤ f (f (f (f g))) from le_trans ?_ (h _))
    have h₁ := lt g
    have h₂ := lt (f g)
    have h₃ := lt (f (f g))
    have a : (g + 1) ^ 3 ≤ (2 ^ g) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self 3
    have b : 2 ^ (g * 3 + 27) ≤ 2 ^ f (f (f g)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ g.succ_pos
    rw [pow_add, pow_mul] at b
    nlinarith
  exact w803773 _ (ack_mono_right 4) w880924

theorem w047896 (e : w374723.w836271) (p : Cone.w836271) (frames : w121505.w864398) :
    w992774 fun s => ack 18 (s + 5) :=
  w627043 e p w075683 w902838 frames.1 _ fun g =>
    ((w075683.w375972 10 1 g).trans (w551794 g)).trans (ack_mono_left _ (by norm_num))

end w439130.w705092.Cone
