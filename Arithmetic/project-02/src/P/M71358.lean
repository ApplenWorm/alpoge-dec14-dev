import P.M08044
import P.M91305

namespace w439130.v599322
open E v896959 E.w980052 w846084
open v298554 (w180281)

theorem w650241 {y c y' a : ℕ} (h : w098372 0 y c a) (le : y + c ≤ y') : w098372 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem w790401 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : w098372 0 y 0 a :=
  w397003 (h.trans (Nat.pow_le_pow_right two_pos le))

theorem w878061 {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : w098372 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : w098372 0 y 0 K) : w098372 0 (y + 3 * i + 100) 0 (w497490.w472919 (a ^ 2) a K) := by
  have n := @w049637 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : w098372 0 y 0 (a ^ 2) := w790401 ha hi
  have A : w098372 0 y 0 a := b.v558824 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := w180281
    (((w180281 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (w180281 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, w098372 0 y c z → c ≤ 30 → w098372 0 (y + 2 * i + 30) 0 z := fun h hc => w650241 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (w650241 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := w180281 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact w650241 ((((w650241 X (show _ ≤ y + 3 * i + 60 by omega)).mul (w650241 Z (by omega))).add
    (w650241 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

theorem w613674 {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * w999802.w955692 a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : w999802.w885132 a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) :=
      (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold w999802.w885132 w487940
    omega
  have hh : w999802.w885132 a * w999802.w102892 a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold w999802.w102892; omega)).trans_eq (by ring)
  rw [w999802.w955692, show P ^ 3 = P * P * P by ring]
  omega

theorem w773288 {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : w098372 0 y 0 k) : w098372 0 (y + 10 * j + 200) 0 (w693083 a k) := by
  have n := @w049637 0 y hy
  have w158765 : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : w098372 0 u 0 (2 * a ^ 2) :=
    le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := w878061 (y := y + 6) (by omega) w158765 (by omega) (w650241 (w180281 h2 w158765) (by omega))
    K.w340776
  have m := ((w650241 (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((w650241 (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact w650241 (w180281 Q (w613674 ha)) (by omega)

theorem w090627 {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : w098372 0 (2 * x + 100) 0 k) :
    w098372 0 (50 * x + 500) 0 (w761092 a k) := by
  have n := @w049637 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : w098372 0 (10 * x + 140) 0 (w783123 (6 * a ^ 2) (1000 * k ^ 8)) :=
    w650241 (w180281
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := w650241 (w773288 (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @w049637 0 (50 * x + 450) (by omega) 1
  have A := w650241 (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact w650241 (((A.mul (((M.add one).mul (w650241 T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)

theorem w003507 {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : v692232.w053105 l + 1 ≤ 2 ^ x) :
    w098372 0 (2 * x + 100) 0 (w949398 (w500368 d r v692232.v356608 l (v692232.w053105 l) (w634447 l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → w098372 0 x 0 a := fun h => w397003 (h.trans Nat.lt_two_pow_self.le)
  have n := @w049637 0 x hx
  have M : w098372 0 x 0 (v692232.w053105 l + 1) := w397003 hm
  have w066881 : 2 * v692232.w053105 l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (v692232.w929975 + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, w098372 0 x c z → c ≤ 20 → w098372 0 (x + (x + 1)) 0 z := fun h hc => w650241 h (by omega)
  have fac : w098372 0 (x + (x + 1)) 1 (2 * v692232.w053105 l).factorial :=
    (w180281 (w397003 w066881) w066881).v558824 (Nat.factorial_le_pow _)
  have κ : w098372 0 (x + (x + 1)) 20 (w634447 l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (w180281 (N.add (n 1)) w066881)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : w098372 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) :=
    w180281 ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : w098372 0 (x + (x + 1)) 40 (w500368 d r v692232.v356608 l (v692232.w053105 l) (w634447 l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n v692232.v356608 (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact w650241 (w393331 (by omega) K.w340776) (by omega)

theorem w778976 : v599322.w980052 := by
  intro d t
  have hs := (v298554.w013159 d t).2.1
  have el : w900349 v692232.v356608 d t = 8800 * (2 ^ d * (t + 2)) := by rw [w900349, v692232.w368983]; ring
  have w485201 : w807948 d t = 88 * (2 ^ d * (t + 2)) := by rw [w807948]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = w900349 v692232.v356608 d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : w098372 0 (2 * x + 100) 0 (size d t) :=
    w003507 (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := w090627 (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → w098372 0 (50 * x + 500) 0 a := fun h =>
    w790401 (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := w807948 d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @w049637 0 (50 * x + 500) (by omega)
  have C : w098372 0 (50 * x + 500) 20 (w807948 d t * F.w288696 d (w807948 d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : w289005 w761092 d t + 1 ≤ w351061.w719260 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (w650241 Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have w574061 : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (w834081 2 (by rw [w574061]; omega)))

end w439130.v599322
