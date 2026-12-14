import P.M98206
import P.M05632
import P.M58490
import P.M37326
import P.M56999

namespace w353565.H

open NumberField w217432 v790910 Matrix Complex

def w145145 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem v692636.v888293 (h : v692636 f) : w145145 f := ⟨h.1, h.2.1⟩

theorem w184465 (k : ℕ) : w145145 fun _ => k := ⟨.const _, monotone_const⟩

theorem w772837 : w145145 fun n => n := ⟨.id, monotone_id⟩

theorem w145145.add (h : w145145 f) (k : w145145 g) : w145145 fun n => f n + g n := ⟨w450817.w947723 h.1 k.1, h.2.add k.2⟩

theorem w145145.mul (h : w145145 f) (k : w145145 g) : w145145 fun n => f n * g n :=
  ⟨w450817.w040872 h.1 k.1, fun _ _ e => Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem w145145.pow (h : w145145 f) (k : w145145 g) : w145145 fun n => (f n + 1) ^ g n :=
  ⟨w450817.v100079 (w450817.w947723 h.1 (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (k.2 e))⟩

theorem w145145.comp (h : w145145 f) (k : w145145 g) : w145145 fun n => f (g n) := ⟨h.1.comp k.1, h.2.comp k.2⟩

theorem v692636.at (h : v692636 f) (k : w145145 g) : w145145 fun n => f (g n) := h.v888293.comp k

theorem w145145.w246440 (h : w145145 f) (k : ∀ n, n < f n) : v692636 f := ⟨h.1, h.2, k⟩

theorem w145145.w156478 (h : w145145 f) : v692636 fun n => f n + n + 1 :=
  ((h.add w772837).add (w184465 1)).w246440 fun n => by omega

variable {L : w870640} [NumberField L] {m n : ℕ}
end w353565.H
