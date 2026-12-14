import P.M62387
import P.M91305

namespace w439130.v298554
open E v896959 E.w980052

theorem w853364 (n : ℕ) : w468998 2000 n ≤ 2 ^ (12 * n + 48) := by
  have hP : n < 2 ^ n := Nat.lt_two_pow_self
  have hQ : 1755 ^ n ≤ 2 ^ (11 * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hPQ : 2 ^ n ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have hP1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ (12 * n + 48) = 2 ^ 48 * (2 ^ n * 2 ^ (11 * n)) := by ring
  have hm : max (max n 10) 2000 ≤ n + 2000 := by omega
  have hB : w188202 2000 n ≤ 2023 * 2 ^ (11 * n) := by unfold w188202 w487940; omega
  have hC : w355463 2000 n ≤ w188202 2000 n * w333408 n + (100 * n + 610) := by unfold w355463; omega
  unfold w468998
  rw [e]
  have hc : w333408 n = 1729 * 2 ^ n := rfl
  rw [hc] at hC ⊢
  generalize w188202 2000 n = B at *
  generalize 2 ^ n = P at *
  generalize 2 ^ (11 * n) = Q at *
  nlinarith

variable {y : ℕ} (hy : 20 ≤ y)
include hy

theorem w250470 {a : ℕ} (ha : a ≤ 2 ^ y) : w098372 0 y 6 (200 * w468998 2000 a ^ 2) := by
  have h1 : 200 * w468998 2000 a ^ 2 ≤ 2 ^ (24 * a + 104) := by
    calc 200 * w468998 2000 a ^ 2 ≤ 2 ^ 8 * (2 ^ (12 * a + 48)) ^ 2 := 
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (w853364 a) 2)
      _ = 2 ^ (24 * a + 104) := by ring
  have w739633 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
  have h2 : 24 * a + 104 ≤ 2 ^ (y + 6) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem w801231 {a : ℕ} (ha : a ^ 2 ≤ 2 ^ y) : w098372 0 y 3 (3 ^ (a ^ 2 + a + 8)) := by
  have h1 : 3 ^ (a ^ 2 + a + 8) ≤ 2 ^ (2 * (a ^ 2 + a + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have w739633 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 3) = 8 * 2 ^ y := by ring
  have w824370 : a ≤ a ^ 2 := by nlinarith
  have h2 : 2 * (a ^ 2 + a + 8) ≤ 2 ^ (y + 3) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem w957383 {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : w098372 1 y 0 k) :
    w098372 1 y 6 (w783123 a k) := by
  have n := @w049637 1 y hy
  unfold w783123
  exact ((((n 2).mul hk).add (n 2)).v994885 (w801231 hy ha)).mono (c' := 6) (by decide)

theorem w878061 {a K : ℕ} (ha : a ≤ 2 ^ y) (hK : w098372 1 y 0 K) : w098372 1 y 80 (w497490.w472919 (a ^ 2) a K) := by
  have n₀ := @w049637 0 y hy
  have n := @w049637 1 y hy
  have A : w098372 0 y 0 a := w397003 ha
  have b₀ := A.pow 2
  have b := b₀.up
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).v994885 b₀)).mul hK).add (n 1)))).mono (c' := 20) (by decide)
  have Ab := (((n 4).mul A.up).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).v994885 ((n₀ 25).add b₀)).mul (E.v994885 (b₀.add (n₀ 2)))).v994885 ((n₀ 8).mul (A.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul A.up).mul H).mul b).mul (E.pow 3)).mul (Ab.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul A.up).mul (E.pow 3)).mul Ab).mul (Y.v994885 ((n₀ 2).mul b₀))).add (n 100)).mono
    (by decide)

theorem w252039 {a m : ℕ} (ha : a ≤ 2 ^ y) (hm : w098372 1 y 0 m) : w098372 1 y 8 (w816080.w967671 a m) := by
  have n := @w049637 1 y hy
  unfold w816080.w967671
  exact (((n 100).mul (hm.pow 3)).v994885 (w250470 hy ha)).mono (c' := 8) (by decide)

theorem w641817 {a k : ℕ} (ha : a ≤ 2 ^ y) (hk : w098372 1 y 0 k) : w098372 1 y 96 (w816080.w261680 a k) := by
  have n := @w049637 1 y hy
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := (w878061 (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 6)))
    K.w340776).w505967
  have m := (((n 2).mul hk).mul D).mono (c' := 88) (by decide)
  have P := (w252039 (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 88)))
    m.w340776).w505967
  unfold w816080.w261680
  exact P.mono (by decide)

theorem w989028 {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : w098372 1 y 0 k) :
    w098372 1 y 106 (w262951 w816080.w261680 a k) := by
  have n := @w049637 1 y hy
  have T := w957383 hy ha hk
  have h5 : 5 * a ^ 2 ≤ 2 ^ (y + 6) := by
    have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
    omega
  have M := (w641817 (le_add_right hy) h5 T.w340776).w505967
  unfold w262951
  exact ((M.add (n 1)).mul T).mono (by decide)

theorem w090627 {a k : ℕ} (ha : a ^ 4 ≤ 2 ^ y) (hk : w098372 1 y 0 k) : w098372 1 y 122 (w761092 a k) := by
  have n := @w049637 1 y hy
  have K := ((n 1000).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have w911673 : (6 * a ^ 2) ^ 2 ≤ 2 ^ (y + 10) := by
    have e : (6 * a ^ 2) ^ 2 = 36 * (a ^ 2 * a ^ 2) := by ring
    have w033666 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    have w739633 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
    have e' : 2 ^ (y + 10) = 1024 * 2 ^ y := by ring
    rw [e, e']
    rw [w033666] at ha
    linarith
  have L := (w989028 (le_add_right hy) w911673 K.w340776).w505967
  have A := ((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have B := ((A.mul (L.add (n 1))).pow 2).mono (c' := 122) (by decide)
  exact B

omit hy in
theorem w510671 (h : w641564) : w980052 := by
  intro d t
  obtain ⟨-, hs, -, w512847⟩ := h d t
  obtain ⟨y, w445233⟩ : ∃ y, y = 4 * w900349 v692232.v356608 d t + 32 := ⟨_, rfl⟩
  have el : w900349 v692232.v356608 d t = 8800 * (2 ^ d * (t + 2)) := by rw [w900349, v692232.w368983]; ring
  have w485201 : w807948 d t = 88 * (2 ^ d * (t + 2)) := by rw [w807948]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  have hy : 20 ≤ y := by omega
  have w331628 : 2 ^ (w900349 v692232.v356608 d t + 11) ≤ 2 ^ y := Nat.pow_le_pow_right two_pos (by omega)
  have hll : w900349 v692232.v356608 d t < 2 ^ (w900349 v692232.v356608 d t + 11) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have w122819 : v022429 d t ^ 4 ≤ 2 ^ y := by
    calc v022429 d t ^ 4 ≤ (2 ^ (w900349 v692232.v356608 d t + 8)) ^ 4 := Nat.pow_le_pow_left hs 4
      _ = 2 ^ (4 * w900349 v692232.v356608 d t + 32) := by ring
      _ = 2 ^ y := by rw [w445233]
  have w376869 : 8 * v022429 d t ≤ 2 ^ y := by
    have e : 2 ^ (w900349 v692232.v356608 d t + 11) = 8 * 2 ^ (w900349 v692232.v356608 d t + 8) := by ring
    omega
  have Z : w098372 1 y 0 (size d t) :=
    w512847.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos w376869))
  have B := w090627 hy w122819 Z
  have R : w098372 0 y 0 (w807948 d t) := w397003 (by rw [Nat.add_zero]; omega)
  have D : w098372 0 y 0 d := w397003 (by rw [Nat.add_zero]; omega)
  have n₀ := @w049637 0 y hy
  have one := @w049637 1 y hy 1
  have C : w098372 0 y 20 (w807948 d t * F.w288696 d (w807948 d t)) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono
      (by decide)
  have X : w636332 d t + 1 ≤ w351061.w719260 3 (y + 132) :=
    ((((C.up.add B).add ((B.add one).mul Z)).add one).add one).mono (c' := 132) (by decide)
  have w574061 : 10 ^ 5 * 2 ^ d * (t + 2) = 100000 * (2 ^ d * (t + 2)) := by ring
  calc w636332 d t < w636332 d t + 1 := Nat.lt_succ_self _
    _ ≤ w351061.w719260 3 (y + 132) := X
    _ ≤ w351061.w719260 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1) := w834081 3 (by rw [w574061]; omega)

end w439130.v298554
