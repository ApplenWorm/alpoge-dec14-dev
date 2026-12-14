import P.M68451
import P.M86607
import P.M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w678882
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : w682062 e) {d j : ℕ} {y : r.O}
theorem w547456 (w603763 : w300258) (wt : w460388) : w701680 := fun _ => ⟨1, one_pos, fun p e _ p1 r n c B B' d j m h => by
  have st : ∀ a b, (∀ i k, N r a (b + 2) (c i k)) → ∀ i k, N r (a / p) b (c i k) := fun a b x i k => by
    choose s z q using x
    have t : r.τ.1 ^ a • c = (of s).map r.ι + (p : r.O) ^ (b + 2) • of z := Matrix.ext q
    have := congrFun₂ (show r.τ.1 ^ a • (p : r.O) ^ 2 • c.map r.φ = (B * of s * B').map r.ι + (p : r.O) ^ (b + 2) •
      (B.map r.ι * of z * B'.map r.ι) by
        rw [h, ← smul_mul_assoc, ← mul_smul_comm, t, mul_add, add_mul, Matrix.map_mul, Matrix.map_mul, mul_smul_comm, smul_mul_assoc]) i k
    exact w826977 r wt (w408104 r (w408104 r ⟨_, _, by rw [← mul_assoc (p : r.O), ← sq]; exact this⟩))
  have it : ∀ t a b, (∀ i k, N r a (b + 2 * t) (c i k)) → ∀ i k, N r (a / p ^ t) b (c i k) := fun t => by
    induction t with
    | zero => exact fun a b x => by simpa using x
    | succ t ih => exact fun a b x => by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact ih _ _ (st a (b + 2 * t) x)
  have z : ∀ i k b, N r 0 b (c i k) := fun i k b => by
    generalize hm : j + d * b + 4 * d = t
    have := it (2 * t) (d * (b + 2 * (2 * t)) + j) b (fun i k => (w697783 r _ (m i k)).imp fun _ x => x.imp fun _ q => by
      rw [pow_add, mul_assoc, q]) i k
    have l : (t + 1) ^ 2 ≤ p ^ (2 * t) := by rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_pow_self p1) 2
    rwa [Nat.div_eq_of_lt (by nlinarith [Nat.mul_le_mul_right t (show 4 * d ≤ t by omega)])] at this
  choose s q using fun i k => w160042 r w603763 (w501368 r {y | ∀ b, N r 0 b y} (fun y x => by
    obtain ⟨s, w, q⟩ := x 1
    refine ⟨s, w, fun b => ?_, by linear_combination (norm := (rw [w916375]; ring1)) q⟩
    obtain ⟨s', w', q'⟩ := x (b + 1)
    exact w408104 r ⟨s' - s, w', by rw [map_sub]; linear_combination q' - q⟩) (z i k))
  exact ⟨of s, Matrix.ext q⟩⟩
end w581521.w380013.w678882
