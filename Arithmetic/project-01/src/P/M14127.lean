import P.M12325
import P.M35996

namespace w439130.w276051.w742008
open w439130.V.w618655

def v440608 (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

theorem w147045 : w767388 v440608 := ⟨fun _ _ h => (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
  (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right h 2)), fun _ => le_rfl⟩

theorem w375972 (i b : ℕ) : w126701^[i] v440608 b ≤ _root_.ack (4 + i + 1) (b + 5) :=
  add_comm b 5 ▸ (w069405 (fun b => (Nat.le_add_right _ _).trans (w113907 b)) i b).trans
    (w120644 _ 5 b)

end w439130.w276051.w742008
