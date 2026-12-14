import P.M15797

namespace w439130.w705092.w541206.v228379.w429976

theorem w266739 : Monotone ex := by
  intro a b h
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w767945 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := by
  unfold ex
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem w196191 (n : ℕ) : 2 * n + 1 ≤ ex n := by
  have := w767945 n
  nlinarith

theorem w938894 (g : ℕ) : Monotone fun k => ex^[k] g := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := w196191 (ex^[k] g)
  omega

def w999382 (g : ℕ) : ℕ := 8 * ex (ex (ex^[20 * (9 * g + 3)] g))

theorem w751078 (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := w767945 g
    nlinarith
  have h2 : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc (4 * g + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex g) := w767945 _
  exact h2.trans (w938894 g (show 2 ≤ 20 * (9 * g + 3) by omega))

theorem w947878 (g : ℕ) : ex (ex (4 * g)) ≤ w999382 g := by
  have h : 4 * g ≤ ex^[20 * (9 * g + 3)] g := by
    have := w751078 g
    nlinarith
  unfold w999382
  have := w266739 (w266739 h)
  omega

theorem w511039 {m : ℕ} (hm : 2 ≤ m) : 8 * (m + 1) ^ 2 ≤ ex m := by
  unfold ex
  have h1 : (m + 2) ^ 4 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 16 ≤ (m + 2) ^ 2 := by nlinarith
  have h3 : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by ring
  nlinarith

theorem w980784 (g k : ℕ) : ex^[k + 1] g = ex (ex^[k] g) :=
  Function.iterate_succ_apply' ex k g

theorem w493357 (n : ℕ) : 2 ≤ ex n := by
  unfold ex
  calc 2 ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _

theorem w510646 (n : ℕ) : n.factorial ≤ ex n := by
  unfold ex
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w149194 {g : ℕ} (hg : 0 < g) : 20 * (9 * g + 3) + 5 ≤ ex^[9] g := by
  have h1 : 2 * g + 1 ≤ ex^[1] g := by
    rw [w980784]; exact w196191 g
  have h2 : 8 * (ex^[1] g + 1) ^ 2 ≤ ex^[2] g := by
    rw [w980784 g 1]; exact w511039 (by omega)
  have h3 : 8 * (ex^[2] g + 1) ^ 2 ≤ ex^[3] g := by
    rw [w980784 g 2]; exact w511039 (by nlinarith)
  have w004267 : ex^[3] g ≤ ex^[9] g := w938894 g (by norm_num)
  nlinarith

theorem w749615 {g k : ℕ} (hg : 0 < g) (hk : k ≤ 20 * (9 * g + 3) + 5) : ex^[k] g ≤ w531275 g := by
  unfold w531275
  exact w938894 g (hk.trans (w149194 hg))

theorem w986528 (g : ℕ) :
    2 * w999382 g + 1 ≤ ex^[20 * (9 * g + 3) + 3] g := by
  unfold w999382
  have e2 : ex (ex (ex^[20 * (9 * g + 3)] g)) = ex^[20 * (9 * g + 3) + 2] g := by
    rw [w980784, w980784]
  rw [e2, w980784 g (20 * (9 * g + 3) + 2)]
  have hm : 2 ≤ ex^[20 * (9 * g + 3) + 2] g := by
    rw [w980784 g (20 * (9 * g + 3) + 1)]; exact w493357 _
  have := w511039 hm
  nlinarith

theorem w024456 {g : ℕ} (hg : 0 < g) :
    5 * ((4 * g + 2) ^ 2 * (2 * w999382 g + 1)) ≤ w531275 g := by
  set m := ex^[20 * (9 * g + 3) + 3] g with hm
  have hB := w986528 g
  have hsq : (4 * g + 2) ^ 2 ≤ m :=
    (w751078 g).trans (w938894 g (by omega))
  have w304552 : 2 ≤ m := by rw [hm]; exact w980784 g _ ▸ w493357 _
  have w424931 : 8 * (m + 1) ^ 2 ≤ ex^[20 * (9 * g + 3) + 4] g := by
    rw [w980784]; exact w511039 w304552
  have w728137 : (4 * g + 2) ^ 2 * (2 * w999382 g + 1) ≤ m * m := Nat.mul_le_mul hsq hB
  calc 5 * ((4 * g + 2) ^ 2 * (2 * w999382 g + 1)) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[20 * (9 * g + 3) + 4] g := w424931
    _ ≤ w531275 g := w749615 hg (by omega)

theorem w735485 {g : ℕ} (hg : 0 < g) : (ex (w999382 g) + 2) * (small g + 1) ≤ w531275 g := by
  have w347809 := w986528 g
  set k := 20 * (9 * g + 3) with hk
  have hB : w999382 g ≤ ex^[k + 3] g := by omega
  have w180367 : ex (w999382 g) ≤ ex^[k + 4] g := by
    rw [w980784]; exact w266739 hB
  have hs0 : 2 ≤ ex^[k] g := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', w980784]; exact w493357 _
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[k] g := w751078 g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[k + 1] g := by
    rw [w980784]
    have := w511039 hs0
    have e : (4 * g + 2) ^ 4 = (4 * g + 2) ^ 2 * (4 * g + 2) ^ 2 := by ring
    have := Nat.mul_le_mul hsq hsq
    nlinarith
  have w740289 : small g ≤ ex^[k + 4] g := by
    unfold small
    calc ((4 * g + 2) ^ 4).factorial ≤ ex ((4 * g + 2) ^ 4) := w510646 _
      _ ≤ ex (ex^[k + 1] g) := w266739 h4
      _ = ex^[k + 2] g := (w980784 g (k + 1)).symm
      _ ≤ ex^[k + 4] g := w938894 g (by omega)
  set m := ex^[k + 4] g with hm
  have w304552 : 2 ≤ m := by rw [hm]; exact w980784 g _ ▸ w493357 _
  have w424931 : 8 * (m + 1) ^ 2 ≤ ex^[k + 5] g := by
    rw [w980784]; exact w511039 w304552
  have w728137 : (ex (w999382 g) + 2) * (small g + 1) ≤ (m + 2) * (m + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc (ex (w999382 g) + 2) * (small g + 1) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[k + 5] g := w424931
    _ ≤ w531275 g := w749615 hg (by omega)

end w439130.w705092.w541206.v228379.w429976
