import P.M28064

namespace w439130.w705092.w541206.v228379.w200779.w957224
open w439130.w705092.w541206

theorem w476810 (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem w266940 (s : ℕ) : 8 * s ≤ ex s := by
  have h : 8 * s ≤ (s + 2) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((s : ℤ) - 2)]
  exact le_trans h (w476810 s)

theorem w196191 (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := w476810 s
  nlinarith

theorem w778249 (s : ℕ) : s < ex s := by
  have := w196191 s
  omega

theorem w767945 (s : ℕ) : s ^ 2 ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) 2) (w476810 s)

theorem w665899 (s : ℕ) : 2 ^ s ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega))

theorem w510646 (s : ℕ) : s.factorial ≤ ex s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [ex]
  · exact le_trans (Nat.factorial_le_pow s)
      (le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem w197458 : Monotone ex := fun a b h =>
  le_trans (Nat.pow_le_pow_left (by omega) (a + 2)) (Nat.pow_le_pow_right (by omega) (by omega))

theorem w534643 (n : ℕ) : Monotone ex^[n] := w197458.iterate n

theorem w247299 (n s : ℕ) : n + s ≤ ex^[n] s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have := ih (ex s)
    have := w778249 s
    omega

theorem w984922 {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact w534643 m (le_trans (Nat.le_add_left s k) (w247299 k s))

theorem w850564 (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := w476810 g
    nlinarith
  calc (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ ex (ex g) := w767945 _
    _ = ex^[2] g := rfl

theorem w785985 (g : ℕ) : small g ≤ ex^[4] g := by
  have h2 := w850564 g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = ((4 * g + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex^[2] g) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ ex (ex^[2] g) := w767945 _
      _ = ex^[3] g := (Function.iterate_succ_apply' ex 2 g).symm
  calc small g = ((4 * g + 2) ^ 4).factorial := rfl
    _ ≤ (ex^[3] g).factorial := Nat.factorial_le h4
    _ ≤ ex (ex^[3] g) := w510646 _
    _ = ex^[4] g := (Function.iterate_succ_apply' ex 3 g).symm

end w439130.w705092.w541206.v228379.w200779.w957224
