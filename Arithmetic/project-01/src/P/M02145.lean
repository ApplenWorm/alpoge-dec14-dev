import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace w439130.w078010

def w529892 (T g : ℕ) : ℕ := T * (g + 1) + g + 4

def w201044 (T g n : ℕ) : ℕ := g * (g + w529892 T g * (n * g + g + 1) + 1)

def w308124 (T g n len : ℕ) : ℕ :=
  ((g + n + g + w529892 T g + 2) * (w201044 T g n + 2) ^ len) ^ 10

def w089089 (T g n len : ℕ) : ℕ := w308124 T g n len ^ 3 + w529892 T g + 2 * g + 4

theorem w436689 (T g n len : ℕ) {a : ℕ} (ha : a < len) :
    w201044 T g n * (w201044 T g n + 2) ^ a ≤ w089089 T g n len := by
  unfold w089089 w308124
  set H := w201044 T g n
  set K := g + n + g + w529892 T g + 2
  set c := (K * (H + 2) ^ len) ^ 10
  have h1 : H * (H + 2) ^ a ≤ (H + 2) ^ len :=
    calc H * (H + 2) ^ a ≤ (H + 2) * (H + 2) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (H + 2) ^ (a + 1) := by ring
      _ ≤ (H + 2) ^ len := Nat.pow_le_pow_right (by omega) ha
  have h2 : (H + 2) ^ len ≤ K * (H + 2) ^ len := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : K * (H + 2) ^ len ≤ c := Nat.le_self_pow (by norm_num) _
  have h4 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem w576621 (T g n len : ℕ) :
    w308124 T g n len + 1 ≤ w089089 T g n len := by
  unfold w089089
  have h : w308124 T g n len ≤ w308124 T g n len ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  omega

end w439130.w078010
