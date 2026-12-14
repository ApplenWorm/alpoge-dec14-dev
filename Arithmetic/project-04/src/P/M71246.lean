import P.M02287
import P.M41573
import P.M13694
import P.M02597
import P.M37663

namespace w439130.v850939.v567216

open w351061 w387988 w387988.v622112 w387988.w593100 w387988.w875162 Module NumberField

theorem w323176 : w600639 :=
  w108923 w402770 w998910 w793698.1 w793698.2.1 w793698.2.2.2.2.2
    w545620 w956558 w408443 w919594
    w793698.2.2.1

theorem w000500 : w083005 (10 ^ 700) 120 :=
  (w526205 w352910 w247113 w122477
    w593100.w935893 w526578 w712542).2

def w921699 (d : ℕ) : ℕ := 2 ^ 2 ^ (17500 * 2 ^ d)

def w565234 (B : ℕ → ℕ) (d : ℕ) : ℕ := 1000 * B (60 * d ^ 2) + w921699 d ^ 600

theorem w721051 : Monotone w921699 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)))

theorem w295719 (d : ℕ) : 10 ^ 30 * d ^ 7 ≤ w921699 d := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  calc 10 ^ 30 * d ^ 7 = 10 ^ 30 * d ^ 6 * d := by ring
    _ ≤ 10 ^ 54 * d ^ 6 * 2 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hd.le
    _ ≤ w921699 d := w713612 (by omega)

theorem w794266 (h0 : w129082) (h1 : w118550) (h2 : w208810)
    (h3 : w220962) (h4 : w048152) (h5 : w540610) (w911673 : w140468)
    (h7 : w813638) (w376869 : w796750) (B : ℕ → ℕ) (hB : w873721 B) :
    w472721 (w565234 B) :=
  h2 (h0 w122477 w273512 w526578 w712542)
    h1 (w376869 h5 h7 w911673 h4 (h3 w323176)) w269856
    (w934489 w807876) w000500
    (fun F _ _ W p hΔ hp h5 hN =>
      have hs := w574628 F W p hp h5 hN
      ⟨hs, by simpa [w452801] using w032504 F W p hΔ hp (by omega) hs⟩)
    w921699 B w721051 (fun d => ⟨w295719 d, w167905 d⟩) hB

theorem w492668 {B : ℕ → ℕ} (h : w472721 B) :
    w716228 fun d _ => B d + 20 := fun F _ _ W p hΔ w624850 hp hB hD =>
  w115672 F W p hΔ hp (le_trans (Nat.le_add_left _ _) hB.le) hD
    (h F W p hΔ w624850 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hB))

end w439130.v850939.v567216
