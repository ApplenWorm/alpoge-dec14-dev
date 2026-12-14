import P.M55969
import P.M88224
import P.M68889

namespace w595962

variable {β D S : ℕ → ℕ}

theorem w534076 (h : ∀ n, w418149 (β n) n fun F => w071226 F.complex (D n).factorial) :
    w350811 β fun n k => w986127 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE w745764 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.w755145 F F' (le_add_left (Nat.mul_le_mul_left 2 hg)) ((h n K A e g F hb hg hK good).v873494
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.v873494 d) (w745764.v873494 d) inv inv'

theorem w764264 (hβ : Computable β) (b : w714951 β) : ∃ H, Computable₂ H ∧ w350811 β H := by
  obtain ⟨D, hD, b⟩ := b
  exact ⟨fun n k => w986127 (D n + k + 2 * β n), w615911.comp (by fun_prop),
    w534076 fun n K _ A e g F hb hg hK good => (b n K A e g F hb hg hK good).1⟩

namespace v531393

def w825686 (b S k : ℕ) : ℕ := w986127 (w194263 (S + 16 * b) + k + 2 * b)

theorem w710885 (s : ∀ n, w179268 (β n) n (S n)) : w350811 β fun n k => w825686 (β n) (S n) k :=
  w534076 (D := fun n => w194263 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).w413977 le_rfl K A e g F hb hg hK good).1

end v531393

end w595962
