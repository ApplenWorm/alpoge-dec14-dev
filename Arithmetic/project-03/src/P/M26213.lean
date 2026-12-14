import P.M26075
import P.M70548

namespace w439130.E
open v896959 w351061

namespace w980052

theorem w808776 (h y c : ℕ) : w719260 h y + c ≤ w719260 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ w719260 h y := Nat.two_pow_pos _
    rw [w719260, pow_add]
    nlinarith

theorem w834081 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : w719260 h y ≤ w719260 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (w808776 h y c)

theorem w742445 (h y : ℕ) : y ≤ w719260 h y := by
  simpa using (Nat.le_add_left y _).trans (w808776 h 0 y)

def w098372 (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ w719260 h (y + c)

variable {h y c c' a b : ℕ}

theorem w098372.mono (ha : w098372 h y c a) (hc : c ≤ c') : w098372 h y c' a :=
  ha.trans (w834081 (h + 2) (Nat.add_le_add_left hc y))
theorem w098372.v558824 (ha : w098372 h y c a) (hb : b ≤ a) : w098372 h y c b := hb.trans ha
theorem w397003 (ha : a ≤ 2 ^ (y + c)) : w098372 h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (w742445 (h + 1) _))
theorem w049637 (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : w098372 h y 0 a :=
  w397003 (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem w098372.pow (ha : w098372 h y c a) (e : ℕ) : w098372 h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (w808776 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem w098372.mul (ha : w098372 h y c a) (hb : w098372 h y c' b) : w098372 h y (max c c' + 2) (a * b) :=
  (w098372.pow (a := 2 ^ 2 ^ w719260 h (y + max c c')) le_rfl 2).v558824
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem w098372.add (ha : w098372 h y c a) (hb : w098372 h y c' b) : w098372 h y (max c c' + 2) (a + b) := by
  refine (w098372.pow (a := 2 ^ 2 ^ w719260 h (y + max c c')) le_rfl 2).v558824
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem w098372.exp (ha : w098372 h y c a) : w098372 (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem w098372.up (ha : w098372 h y c a) : w098372 (h + 1) y c a := ha.exp.v558824 Nat.lt_two_pow_self.le
theorem w098372.v994885 (ha : w098372 (h + 1) y c a) (hb : w098372 h y c' b) : w098372 (h + 1) y (max c c' + 2) (a ^ b) :=
  (w098372.mul (a := 2 ^ 2 ^ w719260 h (y + c)) le_rfl hb).exp.v558824
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem w098372.w340776 (ha : w098372 h y c a) : w098372 h (y + c) 0 a := ha
theorem w098372.w505967 (ha : w098372 h (y + c) c' a) : w098372 h y (c + c') a := by
  rwa [w098372, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : w098372 h y 0 k)
include hy hk

theorem w393331 : w098372 h y 30 (w949398 k) := by
  have n := @w049637 h y hy
  have w456038 := hk.add (n 1)
  have w475049 := hk.add (n 2)
  exact (((n 32).mul (w456038.pow 2)).mul (((((n 128).mul (w475049.pow 2)).mul (w475049.pow 5)).add ((n 16).mul (w475049.pow 5))).add
    ((n 16).mul (w456038.pow 3)))).mono (by decide)

theorem w885770 : w098372 (h + 1) y 80 (w497490.w780137 k) := by
  have n₀ := @w049637 h y hy
  have n := @w049637 (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).v994885 b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).v994885 ((n₀ 25).add b₀)).mul (E.v994885 (b₀.add (n₀ 2)))).v994885 ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.v994885 ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)

theorem w879009 : w098372 (h + 3) y 100 (w815907 w497490.w780137 w933082 k) := by
  have n := @w049637 (h + 1) y hy
  have D := (w885770 (le_add_right hy) ((w049637 hy 20).mul (hk.pow 4)).w340776).w505967
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)

theorem w448740 : w098372 (h + 6) y 130 (w858269 k) := by
  have n := @w049637 (h + 6) y hy
  have S : w098372 (h + 3) y 12 (w949381.w468242 (1000 * k ^ 8)) :=
    (((w049637 hy 1000).mul (hk.pow 8)).add (w049637 hy 4)).exp.exp.exp.mono (by decide)
  have M := (w879009 (le_add_right hy) S.w340776).w505967
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)

omit hy hk

theorem w773648 (S N : ℕ) : v692232.w038215 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [v692232.w038215]
  | succ S ih =>
    rw [v692232.w038215, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [v692232.w269027, v692232.w038215]
    nlinarith

theorem w331648 (d t : ℕ) : w098372 7 (w900349 v692232.v356608 d t) 300 (w160042 d t) := by
  have e : w900349 v692232.v356608 d t = 100 * w807948 d t := by rw [w900349, w807948, v692232.w368983]; ring
  have h1 := w619629 d t
  have h2 := w458562 d t
  rw [w160042, w543805, w882494, w466947]
  generalize w900349 v692232.v356608 d t = l at e ⊢
  generalize w807948 d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @w049637 0 l hy
  have n := @w049637 1 l hy
  have L : w098372 0 l 0 l := w397003 Nat.lt_two_pow_self.le
  have R : w098372 0 l 0 r := L.v558824 (by omega)
  have D : w098372 0 l 0 d := L.v558824 (by omega)
  have m0 : 2 * v692232.w053105 l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [v692232.w053105, v692232.w734432, v692232.w932599, pow_succ]
    omega
  have M : w098372 0 l 8 (v692232.w053105 l) := w397003 (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : w098372 0 l 8 (2 ^ (2 * v692232.w053105 l)) := Nat.pow_le_pow_right two_pos m0
  have κ : w098372 1 l 30 (v692232.w807173 l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (v692232.w929975 + 2) (by decide))))).add (n₀ 1)).up.v994885 S).v558824 (w773648 _ _)).mono
      (by decide)
  have K : w098372 1 l 40 (w500368 d r v692232.v356608 l (v692232.w053105 l) (v692232.w807173 l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ v692232.v356608 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).v994885 (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (w393331 (le_add_right hy) K.w340776).w505967
  have B := (w448740 (le_add_right hy) O.w340776).w505967
  have C : w098372 0 l 20 (r * F.w288696 d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @w049637 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)

theorem w006825 (d t : ℕ) : w900349 v692232.v356608 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : w900349 v692232.v356608 d t = 8800 * (2 ^ d * (t + 2)) := by rw [w900349, v692232.w368983]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end w980052
open w980052

theorem w397164 (d n : ℕ) : w160042 d n ≤ w719260 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (w331648 d n) (w834081 9 ((Nat.add_le_add_left (by decide) _).trans (w006825 d n)))

theorem w086533 (n : ℕ) : v436134 n ≤ w719260 10 (2 ^ 15 * (n + 2)) := by
  have h3 : w098372 8 (w900349 v692232.v356608 1 n) 2 3 := w397003 (by rw [pow_add]; have := Nat.two_pow_pos (w900349 v692232.v356608 1 n); omega)
  exact le_trans ((h3.v994885 (w331648 1 n)).mono (c' := 302) (by decide)) (w834081 10 (w006825 1 n))

theorem w550890 (h : ∀ d n : ℕ, w588642 d (1 / (n + 1)) (w160042 d n)) : w384358 := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w397164 d n)) (zero_le_one.trans (w421693 F))))

theorem w058373 (h : ∀ n : ℕ, w481361 (1 / (n + 1)) (v436134 n)) : w537808 := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w086533 n)) (by positivity))

end w439130.E
