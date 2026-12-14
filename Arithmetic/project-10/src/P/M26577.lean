import P.M62387
import P.M93867
import P.M26213

namespace w439130.v298554
open w351061

theorem w994180 {ε K K' : ℝ} (hK : K ≤ K') (h : w481361 ε K) : w481361 ε K' := by
  intro a b c ha hb hab habc
  refine (h a b c ha hb hab habc).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem w757409 (x : ℕ) : 2 * w719260 3 x ≤ w719260 3 (x + 1) := by
  have h : w719260 2 x + 1 ≤ w719260 2 (x + 1) := E.w980052.w808776 2 x 1
  calc 2 * w719260 3 x = 2 ^ (w719260 2 x + 1) := by
        rw [pow_succ, mul_comm]; rfl
    _ ≤ 2 ^ w719260 2 (x + 1) := Nat.pow_le_pow_right two_pos h
    _ = w719260 3 (x + 1) := rfl

theorem w344988 {A x : ℕ} (hA : A < w719260 3 x) : 3 ^ A ≤ w719260 4 (x + 1) := by
  calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
    _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ w719260 3 (x + 1) :=
        Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans (w757409 x))
    _ = w719260 4 (x + 1) := rfl

theorem w767240 : w146145 := by
  intro n A x hA h
  refine w994180 ?_ (E.v798222.w579723 n A h)
  exact_mod_cast w344988 hA

end w439130.v298554
