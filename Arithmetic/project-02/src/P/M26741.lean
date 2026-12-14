import P.M33428
import P.M71358
import P.M74499

namespace w439130.Flat
open E E.w980052 w439130.w906888.v033979
open v599322 (w650241)
open v298554 (w180281)

theorem w740079 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : w397788 n ≤ 2 ^ (3 * x + 56) :=
  calc w397788 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((w873140.w819447 h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem w809170 {x n b k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (a₁ : b ≤ 2 ^ (2 * x + 6))
    (hk : w098372 0 (2 * x + 100) 16 k) : w098372 0 (36 * x + 430) 0 (w315540 n b k) := by
  have c := @w049637 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  unfold w315540 w009727 w223586 w700570
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have T : w098372 0 (9 * x + 145) 0 (w564828.w783123 b b n k) :=
    w650241 (w180281 ((((c 2).mul hk).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize w564828.w783123 b b n k = R at T
  have c₁ := @w049637 0 (9 * x + 145) (by omega)
  have h2 : w098372 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := v599322.w878061 (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (w650241 (w180281 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).w340776
  have m := ((w650241 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((w650241 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := w650241 (w180281 Q (w740079 h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @w049637 0 (36 * x + 420) (by omega) 1
  exact w650241 (((M.add u).mul (w650241 T (by omega))).mono (c' := 10) (by decide)) (by omega)

end w439130.Flat
