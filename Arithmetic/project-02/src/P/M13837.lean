import P.M15797

namespace w439130.w705092.w541206.v228379.w749534

theorem w481087 (s : ℕ) : s + 2 ≤ ex s :=
  Nat.le_self_pow (by omega) (s + 2)

private theorem w767945 (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem w196191 (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := w767945 s
  nlinarith

private theorem w131184 (s : ℕ) : 4 * s + 4 ≤ ex s := by
  have := w767945 s
  nlinarith

theorem w266739 : Monotone ex := by
  intro a b hab
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w769380 (g : ℕ) : StrictMono fun k => ex^[k] g := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := w481087 (ex^[k] g)
  omega

theorem w938894 (g : ℕ) : Monotone fun k => ex^[k] g :=
  (w769380 g).monotone

theorem w728065 (g : ℕ) {k : ℕ} (hk : 2 ≤ k) : (4 * g + 2) ^ 8 + 2 ≤ ex^[k] g := by
  refine le_trans ?_ (w938894 g hk)
  show (4 * g + 2) ^ 8 + 2 ≤ ex (ex g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · decide
  set x := ex g with hx
  have w353514 : 27 ≤ x := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * g + 1 ≤ x := by
    have := w767945 g
    nlinarith
  have h1 : (4 * g + 3) ^ 9 ≤ (x + 2) ^ (x + 2) := by
    calc (4 * g + 3) ^ 9 ≤ (x + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (4 * g + 2) ^ 8 + 2 ≤ (4 * g + 3) ^ 9 := by
    have e1 : (4 * g + 2) ^ 8 ≤ (4 * g + 3) ^ 8 := Nat.pow_le_pow_left (by omega) _
    have e2 : (4 * g + 3) ^ 9 = (4 * g + 3) ^ 8 * (4 * g + 3) := pow_succ _ _
    have w694113 : 1 ≤ (4 * g + 3) ^ 8 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  exact h2.trans h1

theorem w595182 (g : ℕ) {k : ℕ} (hk : 2 ≤ k) : 2 * small g + 1 ≤ 2 ^ ex^[k] g := by
  set n := (4 * g + 2) ^ 4 with hn
  have hs : small g ≤ 2 ^ (n * n) := by
    calc small g = n.factorial := rfl
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  have hnn : n * n + 2 ≤ ex^[k] g := by
    have := w728065 g hk
    have e : n * n = (4 * g + 2) ^ 8 := by rw [hn, ← pow_add]
    omega
  have h1 : 1 ≤ 2 ^ (n * n) := Nat.one_le_two_pow
  calc 2 * small g + 1 ≤ 2 ^ (n * n + 2) := by rw [pow_add]; omega
    _ ≤ 2 ^ ex^[k] g := Nat.pow_le_pow_right (by omega) hnn

theorem w357308 {g k : ℕ} (hk : k ≤ 110 * g + 70) : ex^[k] g < w531275 g := by
  have h4 : 256 * g + 340 ≤ ex^[4] g := by
    have a1 := w131184 g
    have a2 := w131184 (ex g)
    have a3 := w131184 (ex (ex g))
    have w560602 := w131184 (ex (ex (ex g)))
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    omega
  have w004267 : ex^[4] g ≤ ex^[9] g := w938894 g (by norm_num)
  exact w769380 g (show k < ex^[9] g by omega)

end w439130.w705092.w541206.v228379.w749534
