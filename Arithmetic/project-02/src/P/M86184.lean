import P.M15797

namespace w439130.w705092.w541206.v228379.w373150

private theorem w481087 (s : ℕ) : s + 2 ≤ ex s := by
  unfold ex
  exact Nat.le_self_pow (by omega) _

private theorem w485003 : Monotone ex := by
  intro s s' h
  unfold ex
  calc (s + 2) ^ (s + 2) ≤ (s' + 2) ^ (s + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (s' + 2) ^ (s' + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w496146 {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by have := w481087 (ex^[n] s); omega)

theorem v312080 (n : ℕ) {s s' : ℕ} (h : s ≤ s') : ex^[n] s ≤ ex^[n] s' :=
  w485003.iterate n h

theorem w309421 {a b n s : ℕ} (ha : a ≤ ex^[n] s) (hb : b ≤ ex^[n] s) : a ^ b ≤ ex^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  unfold ex
  calc a ^ b ≤ (ex^[n] s + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (ex^[n] s + 2) ^ (ex^[n] s + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w907253 {a b n s : ℕ} (ha : a ≤ ex^[n] s) (hb : b ≤ ex^[n] s) : a * b ≤ ex^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  unfold ex
  set x := ex^[n] s
  calc a * b ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w526377 (g : ℕ) : small g ≤ ex^[5] g := by
  have h1 : 4 * g + 2 ≤ ex^[1] g := by
    show 4 * g + 2 ≤ ex g
    unfold ex
    calc 4 * g + 2 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := w907253 h1 h1
  have h3 := w907253 h2 h2
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = (4 * g + 2) * (4 * g + 2) * ((4 * g + 2) * (4 * g + 2)) := by ring
      _ ≤ _ := h3
  have h5 := w309421 h4 h4
  unfold small
  exact (Nat.factorial_le_pow _).trans (h5.trans (w496146 (by omega) g))

theorem w427104 {g : ℕ} (hg : 0 < g) : 10000 * g ^ 4 ≤ ex^[3] g := by
  have h1 : 10 * g ≤ ex^[1] g := by
    show 10 * g ≤ ex g
    unfold ex
    calc 10 * g ≤ (g + 2) ^ 3 := by
          have e : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
          omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := w907253 h1 h1
  have h3 := w907253 h2 h2
  calc 10000 * g ^ 4 = 10 * g * (10 * g) * (10 * g * (10 * g)) := by ring
    _ ≤ _ := h3

theorem w296728 {g n : ℕ} (hg : 0 < g) (hn : n ≤ 10000 * g ^ 4) : ex^[n] g ≤ w531275 g := by
  unfold w531275
  exact w496146 (hn.trans ((w427104 hg).trans (w496146 (by omega) g))) g

end w439130.w705092.w541206.v228379.w373150
