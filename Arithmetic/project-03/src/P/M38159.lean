module
public import P.M64160

@[expose] public section

namespace w387988.w898504.w363232
open w351061

theorem w584259 (j x : ℕ) : w719260 (j + 1) x = 2 ^ w719260 j x := rfl

theorem w834081 (j : ℕ) {x y : ℕ} (h : x ≤ y) : w719260 j x ≤ w719260 j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem w742445 (j x : ℕ) : x ≤ w719260 j x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [w584259]; exact ih.trans Nat.lt_two_pow_self.le

theorem w890159 (i j x : ℕ) : w719260 (i + j) x = w719260 i (w719260 j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.add_right_comm, w584259, w584259, ih]

theorem w124848 {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) : w719260 i x ≤ w719260 j y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, w890159]
  exact (w834081 i hxy).trans (w742445 k _)

theorem w216687 : ∀ j, 1 ≤ j → ∀ x, 2 * w719260 j x ≤ w719260 j (x + 1)
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, x => by rw [w584259, w584259]; exact (pow_succ' 2 x).symm.le
  | j + 2, _, x => by
    show 2 * 2 ^ w719260 (j + 1) x ≤ 2 ^ w719260 (j + 1) (x + 1)
    rw [← pow_succ']
    have h1 := w216687 (j + 1) (by omega) x
    have h2 : 1 ≤ w719260 (j + 1) x := by
      have := @Nat.one_le_two_pow (w719260 j x)
      rwa [← w584259] at this
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w614129 (j : ℕ) (hj : 2 ≤ j) (x : ℕ) : w719260 j x ^ 2 ≤ w719260 j (x + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [w584259, w584259, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by have := w216687 i (by omega) x; omega)

theorem w330816 (j : ℕ) (hj : 2 ≤ j) {x y z : ℕ} (hy : y ≤ w719260 j x) (hz : z ≤ w719260 j x) :
    y * z ≤ w719260 j (x + 1) :=
  (Nat.mul_le_mul hy hz).trans ((sq _).symm.le.trans (w614129 j hj x))

private theorem w965375 (d n u g : ℕ) (hu : u = w719260 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d)) (hg : g = 2000 * u ^ 5) :
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (w719260 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      w719260 9 (10 ^ 9 * (n + 1) ^ 2 + d) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * 10 ^ 8 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = w719260 5 (10 ^ 8 * (g + 1) ^ 3) := ⟨_, rfl⟩
  rw [← ha] at hu
  rw [← hE]
  have ha' : a = 300000000 * (n + 1) ^ 2 + d := by rw [ha]; norm_num
  have hn : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hna : 10 * (n + 1) ≤ a := by omega
  have w729677 : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  refine le_trans ?_ (w834081 9 (show a + 10 ≤ 10 ^ 9 * (n + 1) ^ 2 + d by rw [w729677]; omega))
  have w306891 : w719260 3 1 = 16 := rfl
  have w965860 : 16 ≤ u := by rw [hu, ← w306891]; exact w834081 3 (by omega)
  have w524277 : ∀ y x, y ≤ w719260 3 x → y ^ 2 ≤ w719260 3 (x + 1) := fun y x h =>
    (Nat.pow_le_pow_left h 2).trans (w614129 3 (by norm_num) x)
  have hu2 : u + 2 ≤ w719260 3 (a + 1) := by
    have := w216687 3 (by norm_num) a
    rw [← hu] at this; omega
  have hc3 : (u + 2) ^ 3 ≤ w719260 3 (a + 3) := by
    have h4 : ((u + 2) ^ 2) ^ 2 ≤ w719260 3 (a + 3) := w524277 _ _ (w524277 _ _ hu2)
    calc (u + 2) ^ 3 ≤ ((u + 2) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ w719260 3 (a + 3) := h4
  have w927355 : g + 1 ≤ w719260 3 (a + 3) := by
    have h1 : 4096 ≤ u ^ 3 := (by norm_num : 4096 = 16 ^ 3).le.trans (Nat.pow_le_pow_left w965860 3)
    have h2 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h3 : 4096 * u ^ 5 ≤ u ^ 3 * u ^ 5 := Nat.mul_le_mul_right _ h1
    have h4 : ((u ^ 2) ^ 2) ^ 2 ≤ w719260 3 (a + 3) := w524277 _ _ (w524277 _ _ (w524277 _ _ hu.le))
    have h5 : u ^ 3 * u ^ 5 = ((u ^ 2) ^ 2) ^ 2 := by ring
    rw [hg]; omega
  have hV : 10 ^ 8 * (g + 1) ^ 3 ≤ w719260 3 (a + 5) := by
    have h1 : 10 ^ 8 ≤ g + 1 := by
      have : 16 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left w965860 5
      have w384003 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
      have w109450 : (16 : ℕ) ^ 5 = 1048576 := by norm_num
      rw [w384003, hg]; omega
    have h2 : 10 ^ 8 * (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 :=
      calc 10 ^ 8 * (g + 1) ^ 3 ≤ (g + 1) * (g + 1) ^ 3 := Nat.mul_le_mul_right _ h1
        _ = ((g + 1) ^ 2) ^ 2 := by ring
    exact h2.trans (w524277 _ _ (w524277 _ _ w927355))
  have w957510 : E ≤ w719260 8 (a + 5) := by
    have := w890159 5 3 (a + 5)
    rw [hE]; exact (w834081 5 hV).trans this.ge
  have w238992 : E + 2 ≤ w719260 8 (a + 6) := by
    have h1 : 2 * w719260 8 (a + 5) ≤ w719260 8 (a + 6) := w216687 8 (by norm_num) (a + 5)
    have h2 : 2 ≤ w719260 8 (a + 5) := (by omega : 2 ≤ a + 5).trans (w742445 8 _)
    omega
  have w578508 : g ≤ w719260 7 (a + 6) := by
    have := w124848 (show 3 ≤ 7 by norm_num) (show a + 3 ≤ a + 6 by omega)
    omega
  have w109029 : (E + 2) ^ g ≤ w719260 8 (a + 7) :=
    calc (E + 2) ^ g ≤ w719260 8 (a + 6) ^ g := Nat.pow_le_pow_left w238992 g
      _ = 2 ^ (w719260 7 (a + 6) * g) := by rw [show w719260 8 (a + 6) = 2 ^ w719260 7 (a + 6) from rfl, ← pow_mul]
      _ ≤ 2 ^ w719260 7 (a + 7) := Nat.pow_le_pow_right (by norm_num) (w330816 7 (by norm_num) le_rfl w578508)
      _ = w719260 8 (a + 7) := rfl
  have hR : 2 ^ (E + 2) ^ g ≤ w719260 9 (a + 7) := Nat.pow_le_pow_right (by norm_num) w109029
  have w754179 : 10 * 2 ^ (E + 2) ^ g ≤ w719260 9 (a + 8) :=
    w330816 9 (by norm_num) ((by omega : 10 ≤ a + 7).trans (w742445 9 _)) hR
  have w462571 : (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ w719260 9 (a + 9) :=
    calc (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ w719260 9 (a + 8) ^ (10 * (n + 1)) := Nat.pow_le_pow_left w754179 _
      _ = 2 ^ (w719260 8 (a + 8) * (10 * (n + 1))) := by
          rw [show w719260 9 (a + 8) = 2 ^ w719260 8 (a + 8) from rfl, ← pow_mul]
      _ ≤ 2 ^ w719260 8 (a + 9) := Nat.pow_le_pow_right (by norm_num)
          (w330816 8 (by norm_num) le_rfl (hna.trans ((by omega : a ≤ a + 8).trans (w742445 8 _))))
      _ = w719260 9 (a + 9) := rfl
  have w623877 : 2 ^ (u + 2) ^ 3 ≤ w719260 9 (a + 9) :=
    (Nat.pow_le_pow_right (by norm_num) hc3).trans (w124848 (show 4 ≤ 9 by norm_num) (by omega))
  exact w330816 9 (by norm_num) w623877 w462571

private theorem w086902 (h d n : ℕ) (hh : 2 ≤ h) :
    (2 * w719260 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
      w719260 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  have hpos : 0 < h ^ 2 * (n + 1) := Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n)
  rw [Nat.sub_add_cancel hpos, show 10 ^ 9 * (h ^ 2 * (n + 1)) ^ 2 + d = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d by ring]
  obtain ⟨c, hc⟩ : ∃ c, c = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  rw [← hc]
  have w270960 : h + 1 ≤ c := by
    have h1 : h ^ 4 ≤ h ^ 4 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : h ≤ h ^ 4 := Nat.le_self_pow (by norm_num) h
    rw [hc]; nlinarith
  have w646872 : h + 1 ≤ w719260 8 c := w270960.trans (w742445 8 c)
  rw [show w719260 9 c = 2 ^ w719260 8 c from rfl, show w719260 9 (c + 1) = 2 ^ w719260 8 (c + 1) from rfl, ← pow_succ',
    ← pow_mul]
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
    (Nat.pow_le_pow_right (by norm_num) (w614129 8 (by norm_num) c))
  nlinarith [Nat.mul_le_mul_left (w719260 8 c) w646872]

theorem w746564 : w988133 :=
  ⟨fun j _ _ h => w834081 j h, w742445, w965375, w086902⟩

end w387988.w898504.w363232
